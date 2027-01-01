----------------------------MODULE HS--------------------------------------

EXTENDS Naturals, TLC, FiniteSets
CONSTANT
    RingSize,
    MaxRounds

VARIABLE UIDs, states, round

AllUIDs == 1..RingSize

AllMsgs == [
    uid: AllUIDs,
    dir: {"in", "out"},
    hopCount: 1..(2 * RingSize)
]

NullMsg == [
    uid |-> 0,
    dir |-> "null",
    hopCount |-> 0
]

Log2(n) == CHOOSE k \in 0..n : 2^k >= n /\ 2^(k-1) < n

AllStates == [
    uid : AllUIDs,
    send_next : AllMsgs \cup { NullMsg },
    send_prev : AllMsgs \cup { NullMsg },
    status : {"unknown", "leader"},
    phase : 0..Log2(RingSize)
]

TypeOK == 
    /\ UIDs \in Permutations(1..RingSize)
    /\ \forall i \in DOMAIN states : states[i] \in AllStates
    /\ round \in 0..MaxRounds

Init ==
    /\ UIDs \in Permutations(1..RingSize)
    /\ states = [i \in AllUIDs |-> [
            uid |-> UIDs[i],
            send_next |-> [uid |-> UIDs[i], dir |-> "out", hopCount |-> 1],
            send_prev |-> [uid |-> UIDs[i], dir |-> "out", hopCount |-> 1],
            status |-> "unknown",
            phase |-> 0
        ]]
    /\ round = 0

msgFunc == [
    <<state, prev_uid, next_uid>> \in AllStates \X AllUIDs \X AllUIDs |->
    <<state.send_prev, state.send_next>>
]

transFunc == [
    <<state, prevMsg, nextMsg>> 
        \in AllStates \X (AllMsgs \cup { NullMsg }) \X (AllMsgs \cup { NullMsg }) |->
    [state EXCEPT
        !.send_next =
            CASE /\ prevMsg.dir = "out"
                 /\ prevMsg.uid > state.uid
                 /\ prevMsg.hopCount > 1 ->
                 [ prevMsg EXCEPT !.hopCount = @ - 1 ]
              [] /\ nextMsg.dir = "out"
                 /\ nextMsg.uid > state.uid
                 /\ nextMsg.hopCount = 1 ->
                 [ nextMsg EXCEPT !.hopCount = 1, !.dir = "in" ]
              [] /\ prevMsg.dir = "in"
                 /\ prevMsg.uid = state.uid
                 /\ nextMsg.uid = state.uid ->
                 [ uid |-> state.uid,
                   hopCount |-> 2 ^ (state.phase + 1),
                   dir |-> "out"]
              [] /\ prevMsg.dir = "in"
                 /\ prevMsg.uid # state.uid ->
                 prevMsg
              [] OTHER -> NullMsg,
        !.send_prev =
            CASE /\ nextMsg.dir = "out"
                 /\ nextMsg.uid > state.uid
                 /\ nextMsg.hopCount > 1 ->
                 [ nextMsg EXCEPT !.hopCount = @ - 1 ]
              [] /\ prevMsg.dir = "out"
                 /\ prevMsg.uid > state.uid
                 /\ prevMsg.hopCount = 1 ->
                 [ prevMsg EXCEPT !.hopCount = 1, !.dir = "in" ]
              [] /\ nextMsg.dir = "in"
                 /\ nextMsg.uid = state.uid
                 /\ prevMsg.uid = state.uid ->
                 [ uid |-> state.uid,
                   hopCount |-> 2 ^ (state.phase + 1),
                   dir |-> "out"]
              [] /\ nextMsg.dir = "in"
                 /\ nextMsg.uid # state.uid ->
                 nextMsg
              [] OTHER -> NullMsg,
        !.status =
            CASE prevMsg.dir = "out" /\ prevMsg.uid = state.uid -> "leader"
              [] nextMsg.dir = "out" /\ nextMsg.uid = state.uid -> "leader"
              [] state.status = "leader" -> "leader"
              [] OTHER -> "unknown",
        !.phase =
            CASE /\ prevMsg.dir = "in"
                 /\ prevMsg.uid = state.uid
                 /\ nextMsg.uid = state.uid ->
                 state.phase + 1
              [] OTHER -> state.phase
    ]
]

R == INSTANCE Ring WITH size <- RingSize

Next ==
    \/ round < MaxRounds
        /\ round' = round + 1
        /\ R!NextRound
        /\ UNCHANGED UIDs
    \/ round = MaxRounds
        /\ UNCHANGED round
        /\ UNCHANGED UIDs
        /\ UNCHANGED states

AlgoMustProgress == WF_<<round>>(Next)

Spec == Init /\ [][Next]_<<UIDs, states, round>> /\ AlgoMustProgress
-----------------------------------------------------------------

AllMsgsOfRound(s) ==
    ({s[i].send_next : i \in AllUIDs} \cup
    {s[i].send_prev : i \in AllUIDs}) \ {NullMsg}

AllMsgsInRoundHaveSameDirAndHopCount ==
    /\ Cardinality({msg.dir : msg \in AllMsgsOfRound(states)}) <= 1
    /\ Cardinality({msg.hopCount : msg \in AllMsgsOfRound(states)}) <= 1

activeUIDs ==
    { i \in AllUIDs : states[i].send_prev # NullMsg \/ states[i].send_next # NullMsg }

ActiveNodesArePresentTillLeaderElection ==
    "leader" \notin {states[i].status : i \in AllUIDs} => activeUIDs # {}

EventuallyLeaderElected ==
    <>[] \E i \in AllUIDs : /\ states[i].status = "leader"
                            /\ \A j \in AllUIDs : j # i => states[j].status = "unknown"

LeaderHasMaxUID == \A i \in AllUIDs :
    states[i].status = "leader" => states[i].uid = RingSize

=================================================================