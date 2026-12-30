# Same-row argument

Let s=Q43[5],q=H43(6),u=Q44[5],k=H44(5),d=H44(6),v=Q45[4],r=H45(5),y=Q46[4]. Original42 inverse forces fifth5/14. Its SAME sixth output is a low digit<=9 plus a high digit<=6, hence s<=15.

Actual43/44/45 give(s+q)/10=1; u=(s+1)%10+(s+q)%10; k=(u+d)/10; v=u%10+k; (v+r)/10=0; y=v%10+(v+r)%10. Coefficients<=18, actual bits<=1, y=2 or11. Splitting the SAME bounded q,k,r gives(s,q)=(10,0),(12,0),(14,1); the raw(16,1) alternative violates s<=15.

PrefixWindowCaps and high_carry_step produce these equations on the actual rows; no interchangeable suffix inlet is used. All three offsets remain independent. No fullB1 exclusion or cap witness follows.
