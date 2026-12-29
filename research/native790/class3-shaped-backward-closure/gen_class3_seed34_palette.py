exec(open('class3_seed34_palette_diag.py').read())
from pathlib import Path
def siglit(s):return '⟨%d,%d,%s,%s⟩'%(s[0],s[1],str(bool(s[2]&1)).lower(),str(bool(s[2]&2)).lower())
def siglist(a):return '['+','.join(map(siglit,a))+']'
def pairlist(a):return '['+','.join('('+siglit(t)+','+siglit(s)+')' for t,s in a)+']'
Pal=[[s for s in S if any(ok(g,s,v) for v in range(19))] for g in (0,1)]
header='''open Fusion196.Class3BackCriterion (g)
open Fusion196.ColumnBoundarySignature (Sig)
open Fusion196.ColumnBoundaryPairClosure
open Fusion196.ColumnBoundaryRing (next)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
'''
s='import ColumnBoundaryPairClosure\nnamespace Fusion196.Class3PairPaletteData\n'+header
for g in (0,1):
 s+=f'def pal{g} : List Sig := {siglist(Pal[g])}\n'
 s+=f'theorem pal_exact{g} : Fusion196.ColumnBoundaryPalette.palette {g}=pal{g} := by decide +kernel\n#print axioms pal_exact{g}\n'
s+='def pal (x : Nat) : List Sig := if x=0 then pal0 else pal1\n'
for j,d in enumerate(D):s+=f'def d{j} : List Sig := {siglist(d)}\n'
s+='def paletteD (i : Fin 14) : List Sig := ['+','.join(f'd{j}' for j in range(14))+'][i.val]!\n'
for k,t in enumerate(tables):
 for j,p in enumerate(t):s+=f'def p{k}_{j} : PairDomain := {pairlist(sorted(p))}\n'
 s+=f'def table{k} (i : Fin 14) : PairDomain := ['+','.join(f'p{k}_{j}' for j in range(14))+'][i.val]!\n'
s+='end Fusion196.Class3PairPaletteData\n';Path('Class3PairPaletteData.lean').write_text(s)
head=header+'open Fusion196.Class3PairPaletteData\n'
mods=['ColumnBoundaryPairClosure','Class3PairPaletteData']
for j,d in enumerate(D):
 mod=f'Class3PairInit{j}';mods.append(mod);n=(j+1)%14
 s=f'import Class3PairPaletteData\nnamespace Fusion196.{mod}\n'+head
 for k,t in enumerate(d):
  s+=f'theorem gate{k} : initOne {w[j]} {siglit(t)} d{n} pal{w[j]} p0_{j}=true := by decide +kernel\n#print axioms gate{k}\n'
 s+=f'theorem check (u : Sig) (hu : u∈d{j}) : initOne {w[j]} u d{n} pal{w[j]} p0_{j}=true := by\n  simp only [d{j},List.mem_cons,List.mem_nil_iff,or_false] at hu\n  rcases hu with '+ '|'.join('rfl' for _ in d)+'\n'
 for k in range(len(d)):s+=f'  · exact gate{k}\n'
 s+='#print axioms check\n'+f'end Fusion196.{mod}\n';Path(mod+'.lean').write_text(s)
def cases_i():
 s='  have hv : '+ '∨'.join(f'i.val={j}' for j in range(14))+' := by have := i.isLt;omega\n'
 s+='  rcases hv with '+ '|'.join(f'h{j}' for j in range(14))+'\n'
 return s
mod='Class3PairInitCert';mods.append(mod)
s=''.join(f'import Class3PairInit{j}\n' for j in range(14))+f'namespace Fusion196.{mod}\n'+head
s+='theorem check (i : Fin 14) (u : Sig) (hu : u∈paletteD i) : initOne (g i) u (paletteD (next i)) (pal (g i)) (table0 i)=true := by\n'+cases_i()
for j in range(14):
 s+=f'  · have he : i=⟨{j},by decide⟩ := Fin.ext h{j}\n    subst i\n    exact Class3PairInit{j}.check u hu\n'
s+='#print axioms check\nend Fusion196.Class3PairInitCert\n';Path(mod+'.lean').write_text(s)
for r in range(4):
 for j in range(14):
  mod=f'Class3PairRound{r}_{j}';mods.append(mod);pr=(j-1)%14;n=(j+1)%14
  s=f'import Class3PairPaletteData\nnamespace Fusion196.{mod}\n'+head
  pairs=sorted(tables[r][j]);chunks=[pairs[k:k+8] for k in range(0,len(pairs),8)]
  if len(chunks)==1:
   s+=f'theorem check : pruneCheck {w[pr]} {w[j]} p{r}_{pr} p{r}_{j} p{r}_{n} p{r+1}_{j}=true := by decide +kernel\n#print axioms check\n'
  else:
   for k,ch in enumerate(chunks):
    s+=f'def c{k} : PairDomain := {pairlist(ch)}\ntheorem gate{k} : pruneCheck {w[pr]} {w[j]} p{r}_{pr} c{k} p{r}_{n} p{r+1}_{j}=true := by decide +kernel\n#print axioms gate{k}\n'
   s+=f'theorem split : p{r}_{j} = '+'++'.join(f'c{k}' for k in range(len(chunks)))+' := rfl\n'
   s+=f'theorem check : pruneCheck {w[pr]} {w[j]} p{r}_{pr} p{r}_{j} p{r}_{n} p{r+1}_{j}=true := by\n  rw [split]\n  simp only [prune_append,'+','.join(f'gate{k}' for k in range(len(chunks)))+',Bool.and_self]\n#print axioms check\n'
  s+=f'end Fusion196.{mod}\n';Path(mod+'.lean').write_text(s)
 mod=f'Class3PairRound{r}Cert';mods.append(mod)
 s=''.join(f'import Class3PairRound{r}_{j}\n' for j in range(14))+f'namespace Fusion196.{mod}\n'+head
 s+=f'theorem check (i : Fin 14) : pruneCheck (g (prev14 i)) (g i) (table{r} (prev14 i)) (table{r} i) (table{r} (next i)) (table{r+1} i)=true := by\n'+cases_i()
 for j in range(14):
  s+=f'  · have he : i=⟨{j},by decide⟩ := Fin.ext h{j}\n    subst i\n    exact Class3PairRound{r}_{j}.check\n'
 s+='#print axioms check\n'+f'end Fusion196.{mod}\n';Path(mod+'.lean').write_text(s)
Path('t14g6_pair34_modules.txt').write_text('\n'.join(mods)+'\n')
print('modules',len(mods))
