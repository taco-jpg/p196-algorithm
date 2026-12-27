# Shared-family high-second selector

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED. The complete Lean source and four imported audit examples are preserved; author53/0 does not constitute elaboration.

## Uniform incoming obstruction

The physical theorem no_incoming_ten_fourteen_odd_eighteen assumes an admissible predecessor of widthL>=4, output column0=10, column1=14, odd column2, and column3=18. It proves False.

If the predecessor grows, the outer equation forces source column0=9, low carry1=0 and reverse carry1=1. The second output is x%10+(9+1)%10=x%10<=9, contradicting14.

If it does not grow, the first output10 gives source5 with the next low/high carries0/0. The second output14 gives source7 with the following low/high carries0/0. The existing exact zero-zero paired-cell lemma makes the third low carry0 and third reverse carry equal to the parity of the third output. Oddness therefore gives the pair0/1 before the fourth cell. With source columnx<=18, binary outgoing carries a,b, that cell would require a=x/10, 1=(x+b)/10 and 18+10*(a+1)=2*x+b. These equations have no solution: when a=0 the reverse-carry condition forces x=9,b=1 and the emission fails; when a=1 the left side is38 while the right side is at most37. The Lean source uses these exact equations through omega.

The actual theorem actual196_no_ten_fourteen_odd_eighteen works for every Canonical (orbit 196 k) d W with W>=4. At W=4, canonical reflection equates exterior columns0 and3, already contradicting10 versus18. Hence W>=5; the established canonical predecessor construction supplies the SAME actual incoming row and the physical contradiction applies. No finite orbit-window certificate is used.

## Exact shared-family consequence

For an actual row with binary h,a,b,c, b<=c, and prefix [10,5+9*a,5+h+9*b,9+9*c], the public selector proves

(a=1 -> h=0 -> c=b) and (a=1 -> h=1 -> b=0).

Indeed, a=c=1 and h=b make the third column5+h+9*b odd, while the other three columns are10,14,18. The actual obstruction excludes that combination. The two stated consequences then follow from the binary bounds and b<=c.

This argument consumes Canonical orbit membership of the existing row. It does not infer that a local pattern occurs. The only data operation filters the exact twenty previously saved H-family records; no inverse census is rerun.

| Family | Removed existing forms | Remaining forms |
| --- | --- | --- |
| h=0 | [10,14,5,18], with each of the two retained final reverse carries | 8 of10 |
| h=1 | [10,14,15,18], with each of the two retained final reverse carries | 8 of10 |

A remaining local form is not asserted to be globally realizable or to occur in orbit196.

## Full actual-history transport

The full B endpoint consumes the complete shared-family parent497b0937/final06fe020d. It retains every old clock, width, Canonical witness, admissibility hypothesis, whole-column join and low/high carry array. Only two conclusion clauses are appended:

* On the SAME jZ at k-11,widthW-4 under v0/u0=1, uZ=1 implies bZ=0.
* On the SAME jH at k-11,widthL-2, L=W-2, under v1 nongrowing/bE=0, uH=1 implies cH=bH.

The proof applies the generic selector directly to these existing witnesses. It does not choose another predecessor or reprove the parent history. Exact +24/+25-byte frames change the full type17633→17682; their inverse restores the whole parent. The older growing-v1 alternative and the original p/q/r suffix remain literal.

The four full source/audit types are213/228/378/17682 bytes with8/9/18/9 explicit callers. Ten private utilities are literal donor reuse. The author checker preserves complete source/audit bindings, exact type transport, SAME-clock applications, four elementary scalar obligations and the existing-record filter. The supplier's54 checks and prior genuine reviews are separate.

## Remaining obstruction to a uniform return

This removes four guarded local forms at every applicable width. Sixteen shared-family forms remain, and the other original guards are preserved. A proof by induction on the actual clock still needs valid transitions from every surviving guard to a closed family of complete earlier profiles. No such closure, target occurrence, complete guard cover, or resolution of P196 is asserted here.

Strict Lean compilation and independent review remain pending. All files are outside the current fixed native cohort; no original/log/parser endpoint, workflow or ref is touched.
