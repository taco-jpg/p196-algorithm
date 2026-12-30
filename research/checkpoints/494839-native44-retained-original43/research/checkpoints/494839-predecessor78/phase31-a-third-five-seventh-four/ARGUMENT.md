# Original R5 seventh4 history

Status: SOURCE_COMPLETE_INDEPENDENT_REVIEW_PENDING; no native execution.

Premises: original caps,b=0/80/160,actual31[8,10,10,9,13],27A[14,13,6,4,6],25A3[8,12,10,5,11],actual23 seventh5 和 actual27 seventh4. Width10 is derived from the existing R5 refinement. Remaining selects26sixth2; AForward supplies27sixth5/H27(6)=0,28sixth10,29fifth4. Earlier supplies29take4=[17,11,12,11],H29(5)=0,H30(5)=1.

Let c=H27(7),U=Q28[6],d=H28(7),F=Q29[5],e=H29(6),G=Q30[5],f=H30(6). Each carry is its own actual bit. The original edges/recurrences give:

- 4%10+(4+c)%10=U.
- (U+1)%10+(10+(U+d)/10)%10=F.
- F%10+(F+e)%10=G.
- (F+e)/10=0.
- (G+f)/10=1.

U=8+c. If c1,U9; the actual quotient0/1 split gives F<=1,G<=3, contradicting the final recurrence. Hence c0/U8. Its quotient is0, giving F9. The penultimate recurrence forces e0, preserving the valid ninth-coefficient branch; then G18. Exact original prefix extensions give the claimed28/29 rows.

Six complete helpers match003d277; six guarded changes adapt its complete27--30 adapter. No invented width/carry premise or whole-arm exclusion. The rejected clock30 extension is recorded separately. No compiler,replay,solver,census,archive,cache,ledger or ref action occurred.
