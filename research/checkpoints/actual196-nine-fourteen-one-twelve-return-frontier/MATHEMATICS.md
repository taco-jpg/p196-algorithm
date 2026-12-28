# Adjacent returned branch [9,14,1,12] — source pending

The first three incoming edges are forced nongrowing:
[9,14,1,12] <- [4,17,0,6] <- [2,8,10,2] <- [1,4,5,1].
Growing into the first row is excluded by its third emitted column1; growing into the second by its second column17. Growing into [2,8,10,2] would start [11,6+9b,4+9c]; its fourth emission is at least3.

Nongrowing into [1,4,5,1] forces predecessor outer0, violating positivity. Growing gives source [10,3+9b,2+9c,...]. Fourth emission1 forces c=1, next reflected carries0,0 and fourth source column9. The resulting prefix is [10,3+9b,11,9], low carries[0,1,b,1,1], reflected[1,b,1,0,0].

Source width L>=9: widths4/5/6 contradict reflection at indices0/1/2; width7 has odd central column9; width8 identifies carry4 with both1 and0. Since this final edge grows, original width W>=10.

The full public cover retains four canonical witnesses at k-1 through k-4, four admissibility facts, four full next-column joins, three nongrowing flags, the growing flag, exact width relation, four prefixes and eight carry vectors. Both b choices remain. The source imports only the accepted Foundation;27 private templates are literal from the pending companion source. There is no native acceptance or scalar census. P196 remains undecided.
