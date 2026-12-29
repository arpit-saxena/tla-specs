----------------------------------MODULE LCR---------------------------------------
EXTENDS Naturals, TLC
CONSTANT
    RingSize,
    MaxRounds

VARIABLE UIDs, states, round

ASSUME MaxRounds >= RingSize

AllMsgs == (1..RingSize) \cup {0}

AllStates == [
    uid : 1..RingSize,
    send : AllMsgs,
    status : { "unknown", "leader" }
]

Init ==
    /\ UIDs \in Permutations(1..RingSize)
    /\ states = [ i \in 1..RingSize |-> [
            uid |-> UIDs[i],
            send |-> UIDs[i],
            status |-> "unknown"
        ]]
    /\ round = 0

TypeOK == 
    /\ UIDs \in Permutations(1..RingSize)
    /\ \forall i \in DOMAIN states : states[i] \in AllStates
    /\ round \in 0..MaxRounds

msgFunc == [
    <<state, prev, next>> \in AllStates \X (1..RingSize) \X (1..RingSize) |->
    <<0, state.send>>
]

transFunc == [
    <<state, prevNodeMsg, nextNodeMsg>> \in AllStates \X (1..RingSize) \X {0} |->
    CASE prevNodeMsg = 0 -> state
      [] prevNodeMsg < state.uid -> [state EXCEPT !.send = state.uid]
      [] prevNodeMsg = state.uid -> [state EXCEPT !.status = "leader"]
      [] prevNodeMsg > state.uid -> [state EXCEPT !.send = prevNodeMsg]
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

Spec == Init /\ [][Next]_<<UIDs, states, round>>
------------------------------------------------------------------------------------

(******************************** Invariants *****************************)

MaxUidIdx == CHOOSE maxI \in DOMAIN states :
                \A i \in DOMAIN states :
                    states[maxI].uid >= states[i].uid

NoLeaderBeforeLastRound == round < RingSize => \A i \in DOMAIN states :
                                states[i].status = "unknown"

MaxUIDLeaderAfterLastRound == round >= RingSize => \A i \in DOMAIN states:
                                \/ i = MaxUidIdx /\ states[i].status = "leader"
                                \/ states[i].status = "unknown"

====================================================================================