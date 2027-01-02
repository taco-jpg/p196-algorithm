# Nonlinear actual rank release
For odd s≥3, put Z=10^s, R=Z^3, M=Z−1, W=(10Z−1)/11, V=M−W. The ordinary padded s-digit blocks W and V alternate 9/0 and 0/9 respectively. Define D0=W Z²+V Z+M and D1=R+(W−1)Z²+(2V+1)Z+W−1. The exact original reverse-and-add identities are f(D0)=D1 and f(D1)=10R−1.
The repeated source N0=(R+1)D0 follows the true path
```
N0=(R+1) D0
N1=(R+1) D1
N2=(R+1)(10R−1)
N3=11 R (10R−1)
```
All four are nonpalindromes, and their actual widths are 6s,6s+1,6s+2,6s+3 respectively. N0 and N1 are divisible by Z²−1; N2 is divisible by 10R−1 but not even by M: its residue modulo M is exactly18.
## Proof mechanism
W and V are padded palindromes. The block 2V+1 is the alternating padded palindrome 181...1; reverse_s(W−1)=W−Z/10. These give both D clocks by exact block reversal. For N1 write D1=R+B; then N1=R²+(B+1)R+B. B ends8 and B+1<R. Consequently reverse_p(B+1)=reverse_p(B)+10^(p−1) where p=3s. This restores the overlap reversal formula reverse(N1)=(R+1)reverse(D1). N2 uses literal blocks 10 | padded 8 | 9^p; its true reversal is 100R²−20R+1. The last step is therefore exactly N3.
## Scope
This is a safe finite edge transferring an actual minus factor rank 2s to 3s+1, with old factor genuinely released. It does **not** identify N0 with the independently studied canonical rank-2s components, nor prove repeated safe regeneration. Replacing s by (3s+1)/2 would require a new width-compensated actual component edge; divisibility alone does not supply it.
## Verification
Original Lean 4.19 warnings-as-errors and independent official lean4checker replay of exact blob 3f6929c7c8e04e731bc181192bf0f4bde1c6484b both exit0. All nine printed endpoints use only propext, Classical.choice, Quot.sound (some fewer).
The Lean module imports the existing CompressedRankBridge (exact 0ad15817952104d8324601507c50724a422ed291, compile from ../compressed-rank-relay on the original Lean load path) and original P196.Foundations.PalHighTailAlias (exact bdda11e89b435ca8b54dcb05c45fdedd00507a0f).
Run `node check.js` for independent concrete sample verification, not an all-time proof.
