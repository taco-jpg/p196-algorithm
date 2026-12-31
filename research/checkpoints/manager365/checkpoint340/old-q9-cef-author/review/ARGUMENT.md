# SAME old-Q9 coupled C/E/F elimination

Status: SOURCE_ONLY_UNCOMPILED. This is a necessary relation on the supplied rows, with no profile-existence or profile-exclusion claim.

## Supplied rows and room

The entire d301 B/A/R result remains first. Its two actual NongrowingBInverse records supply the B emissions without another inverse proof. The same original OlderData supplies C→B and E→C at width L, and growing F→E at width J with J+1=L. The A window gives W=L+1. The original selected count gives s=7+2*count, count>0, and the same exit is j=s+1≤W/2. Consequently 2<s and s+1<J before either growing F cell is evaluated. The result retains the selected center inequality and this derived room.

Use αX_t=carry X t and βX_t=carry X (widthX−t). For F the outer reflected input at s is βF_(s−1)=carry f (J−(s−1)); this shifted index is not replaced by βF_s.

## Eliminate the genuinely shared ordinary cuts

For one nongrowing row X→Y, the exact adjacent emissions are

Y_s+10(αX_(s+1)+βX_s)=2X_s+αX_s+βX_(s+1),
Y_(s+1)+10(αX_(s+2)+βX_(s+1))=2X_(s+1)+αX_(s+1)+βX_(s+2).

Adding the second equation with weight 10 cancels the same αX_(s+1), giving

Y_s+10Y_(s+1)+100αX_(s+2)+10βX_s+99βX_(s+1)
=2(X_s+10X_(s+1))+αX_s+10βX_(s+2).

Apply this once each to B→A, C→B, E→C, with weights 1,2,4. Every intermediate B/C coefficient cancels. Put
U_t=αB_t+2αC_t+4αE_t and V_t=βB_t+2βC_t+4βE_t,
and X=A_s+10A_(s+1). All these carry triples lie in 0..7. The resulting relation is

X+100U_(s+2)+10V_s+99V_(s+1)
=8(E_s+10E_(s+1))+U_s+10V_(s+2).

The true growing F pair gives

E_s+10E_(s+1)+100αF_(s+2)+10βF_(s−1)+99βF_s
=F_(s−1)+11F_s+10F_(s+1)+αF_s+10βF_(s+1).

This pair also cancels its actual shared ordinary cut αF_(s+1). Substitution eliminates E_s,E_(s+1) and yields the public full shifted F→A balance.

## Recover the three reflected inner cuts

Reducing the exact balance modulo 8 gives

(X+4U_(s+2)+2V_s+3V_(s+1)) mod 8
=(U_s+2V_(s+2)) mod 8.

Let S=X+4U_(s+2)+2V_s and T=U_s+2V_(s+2). Since 3·3≡1 mod 8 and 0≤V_(s+1)≤7,

D=[3·(8+(T mod 8)−(S mod 8))] mod 8
=V_(s+1).

The subtraction is natural subtraction; 8+(T mod 8) is strictly greater than S mod 8. The exact bit bounds then give
βB_(s+1)=D mod 2,
βC_(s+1)=(D/2) mod 2,
βE_(s+1)=D/4.

D is calculated from the actual four endpoint carry triples and the actual A coefficients. It is not a new free carry or chosen state.

The retained final equality is

X+100U_(s+2)+10V_s+99D
+800αF_(s+2)+80βF_(s−1)+792βF_s
=8F_(s−1)+88F_s+80F_(s+1)+8αF_s+80βF_(s+1)+U_s+10V_(s+2).

## Remaining obligation

The three R profiles and every A exception remain in the first conjunct. This theorem removes four shared ordinary intermediate cuts and reconstructs three reflected intermediate cuts, but does not fix the endpoint triples. The original prefixes alone do not supply those later endpoint values. Any subsequent exclusion must constrain those SAME endpoints or the retained F boundary equation using the existing history; no independent bit assignment or complete-word realization is inferred. The raw seventeen-input theorem adds no absolute age/width/occurrence premise and creates no Actual wrapper.
