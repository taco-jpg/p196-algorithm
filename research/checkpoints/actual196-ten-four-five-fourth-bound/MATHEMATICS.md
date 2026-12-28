# The [10,4,5] fourth bound 和 the SAME-q equality guard

SOURCE_ONLY_UNCOMPILED. Three complete public Lean statements 和 expanded imported audits are provided. Their raw type lengths are197/212/2387 bytes, with7/8/11 explicit callers.

## Physical fourth-column bound

For Admissible input p of width L>=4, if its next columns begin[10,4,5], then its next fourth column is at most17. Both incoming width branches are proved.

In the nongrowing branch, the first three paired cells give source columns[5,2,2], low carries[0,0,0,0] 和 reflected carries[0,0,0,1]. Thus the complete fourth NgCell has lo0 和 hi1:
a=x/10, 1=(x+b)/10,
y+10(a+1)=2x+b,
with x<=18 和 a,b<=1.

The x9 wrap remains: it gives a0,b1,y9. When x>=10, a1 和 y+20=2x+b<=37, so y<=17. The Lean scalar lemma destructures the complete cell 和 uses omega. The19 existing nongrowing scalar rows are reused from the prior fourth-bound packet; no new nongrowing census was run.

In the growing branch, the head10 forces source head9, low carry1=0 和 reflected carry1=1. The second output4 和 the reflected quotient force source second14, so low carry2=1. Writing the next two reflected bits as a,b, the third output5 gives
a=(x+b)/10,
5=(x+1)%10+(14+a)%10.
The new scalar lemma derives x=9a 和 a<=b. Its three configurations are (x,a,b)=(0,0,0),(0,0,1),(9,1,1). Hence the reflected contribution to the fourth output, (9a+b)%10, is at most1. The other contribution is a decimal remainder, at most9. The growing fourth output is therefore at most10, which implies the common bound17.

These are statements about the entire physical input with its actual same-array carries. Local rows are not asserted to occur in orbit196.

## Actual lift

For a supplied Canonical actual orbit196 row of width W>=5 beginning[10,4,5], the SAME actual predecessor is obtained with its complete pointwise nextColumns join. The physical bound is transported through that join, yielding actual fourth<=17. There is no exact fourth-column assumption.

## New guard on the complete two-step history

The previous full theorem retains
d@(k,W)=[2,11,9,1+7u],
p@(k-1,W)=[1,5,9,10+4u],
q@((k-1)-1,W-1)=[10,4+9a,5+9b,5+4u+9c],
with every canonical witness, width join, pointwise join, paired carry list 和 quotient equation.

In the u=1 branch, its existing guards give a=0 和 b<=c. If b differs from c, the bit bounds force b=0,c=1. This SAME q then begins[10,4,5,18]. Its width W-1 is at least5 by the retained parent W>=6 bound, so the new actual fourth<=17 theorem applies to that SAME q 和 gives a contradiction. Consequently u=1 implies b=c.

The entire2355-byte parent type is retained literally. Only32 bytes add the guarded equality inside the existing q/a/b/c/t witnesses. TYPE_EXTENSION supplies both complete types 和 the exact inverse. The constructor returns every parent field unchanged. The u=0 branch is not restricted by the new guard.

The remaining u=1 prefix choices are[10,4,5,9] 和[10,4,14,18], as encoded by a=0,b=c in the full type. Their occurrence 和 further incoming histories are not asserted by this packet.

## Verification, provenance 和 remaining obligations

The complete source14570B 和 audit3932B were saved at b3f7c9b29c0f04d683b59acfe8c355dd54cecb56 before the author documents. Eleven utility declarations are literal reuse; an unused head-small helper was omitted before publication. All four full/raw source/audit maps are present.

The author checker passes58/0. It authenticates complete source/audit interfaces, exact parent type recovery, same-q application, full carries 和 the new isolated growing scalar checks. These checks are not genuine full review or native compilation. No prior author checker or accepted proof was replayed.

During this packet, R134 sealed the genuine source/API review of the earlier general-U fourth<=8 supplier at fcbab48f5d806d202cd8e6ab1ffbfe1a7f87c3ed, report cf91ec6b543b15d5a028ad08fe903e9ca644a86b. Its102/0 status 和 complete18810-byte report are retained in AUTHOR_INPUTS, bound to sourcea71ec. That review remains native-pending 和 is not counted as a new result of this packet.

The new source still needs genuine full review 和 native compilation. The full corrected NG-F attachments 和 uniform B-frontier return are unresolved. P196 remains undecided.
