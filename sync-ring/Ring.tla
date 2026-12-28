-------------------------------MODULE Ring--------------------------------------

EXTENDS Naturals

CONSTANT
    size,
    transFunc, \* Assuming identical nodes
    msgFunc

VARIABLE
    states

----------------------------------------------------------------------------------

Prev(i) == ((i-2) % size) + 1
Next(i) == (i % size) + 1

NextRound ==
    LET
        outMsgs == [ i \in 1..size |-> msgFunc[states[i], Prev(i), Next(i)] ]
    IN
        states' = [ i \in 1..size |-> transFunc[
                states[i], outMsgs[Prev(i)][2], outMsgs[Next(i)][1]
            ]]

==================================================================================