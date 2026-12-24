"""Generate rank data from retained certificates, without any graph search.

The constants remain untrusted until the complete finite edge checks pass.
"""
from pathlib import Path
import json, hashlib
from generate_front_triple_certificate import pack, binary_fun

ROOT=Path(__file__).resolve().parent
LEAN=ROOT/'lean' if (ROOT/'lean').is_dir() else ROOT.parents[1]/'lean'
OUT=LEAN/'P196/X07AdaptiveZeros'

def intern(rows, ids, row):
    key=tuple(row)
    if key not in ids:
        ids[key]=len(rows); rows.append(row)
    return ids[key]

def dictionary4(values):
    rows,mats,slices,outer=[],[],[],[]
    ri,mi,si={},{},{}
    for a in range(18):
        sl=[]
        for p in range(19):
            mat=[]
            for f in range(19):
                k=((a*19+p)*19+f)*19
                mat.append(intern(rows,ri,values[k:k+19]))
            sl.append(intern(mats,mi,mat))
        outer.append(intern(slices,si,sl))
    return dict(rows=rows,matrices=mats,slices=slices,outer_ids=outer)

def blocks(xs,n): return [xs[i:i+n] for i in range(0,len(xs),n)]

def packed_fun(name, values, radix):
    packed=[pack(chunk,radix) for chunk in blocks(values,16)]
    for i,value in enumerate(values):
        assert packed[i//16]//radix**(i%16)%radix==value
    return binary_fun(name+'Block',packed)+[
        f'private def {name} (i : Nat) : Nat :=',
        f'  {name}Block (i/16) / {radix}^(i%16) % {radix}']

def main():
    glob=json.loads((ROOT/'global_rank_base.json').read_text())
    loc=json.loads((ROOT/'outer_two_four_tight.json').read_text())
    members=[x for c in glob['cyclic'] for x in c['members']]
    assert len(members)==1761 and len(set(members))==1761
    member_ids={x:i+1 for i,x in enumerate(members)}
    values=[b+128*member_ids.get(i,0) for i,b in enumerate(glob['baseValues'])]
    gd=dictionary4(values)
    assert len(gd['rows'])<=4096 and len(gd['matrices'])<=512
    assert len(gd['slices'])<=32 and max(values)<262144
    rows,mats,mids=[],[],[]
    ri,mi={},{}
    ranks=[]
    for report in loc['reports']:
        rr=[v for v,n in report['rank_runs'] for _ in range(n)]
        assert len(rr)==report['states']
        ranks.extend(rr)
        for block in blocks(rr,361):
            mids.append(intern(mats,mi,[intern(rows,ri,r) for r in blocks(block,19)]))
    assert len(mids)==1761 and len(rows)<=2048 and len(mats)<=1024
    for i,x in enumerate(members):
        assert glob['baseValues'][x]+(19 if i<18 else 51)<=121
        for b in range(19):
            for v in range(19):
                assert rows[mats[mids[i]][b]][v]==ranks[361*i+19*b+v]
    data=dict(global_dictionary=gd,local_rows=rows,local_matrices=mats,
              member_matrix_ids=mids,member_codes=members)
    (ROOT/'coupled_rank_dictionary.json').write_text(json.dumps(data)+'\n')
    ls=['import Lean','','/-! Candidate data; no edge closure is asserted. -/',
        'namespace X07AdaptiveZeros.CoupledRank','',
        f'private def globalOuterCode : Nat := {pack(gd["outer_ids"],32)}','']
    for name,vals,radix in [
        ('globalSliceCode',[pack(r,512) for r in gd['slices']],512**19),
        ('globalMatrixCode',[pack(r,4096) for r in gd['matrices']],4096**19),
        ('globalRowCode',[pack(r,262144) for r in gd['rows']],262144**19),
        ('localMatrixCode',[pack(r,2048) for r in mats],2048**19),
        ('localRowCode',[pack(r,64) for r in rows],64**19)]:
        ls+=packed_fun(name,vals,radix)+['']
    ls+=binary_fun('localIndexCode',[pack(r,1024) for r in blocks(mids,32)])+['']
    ls+=binary_fun('memberCodeBlock',[pack(r,131072) for r in blocks(members,32)])+['']
    finish(ls,data)

def finish(ls,data):
    ls+=r'''
def globalCode (a p f t : Nat) : Nat :=
  let si := globalOuterCode / 32^(a-1) % 32
  let mi := globalSliceCode si / 512^p % 512
  let ri := globalMatrixCode mi / 4096^f % 4096
  globalRowCode ri / 262144^t % 262144

def rankBase (a p f t : Nat) : Nat := globalCode a p f t % 128
def rankIndex (a p f t : Nat) : Nat := globalCode a p f t / 128
def rankGroup (i : Nat) : Nat := if i=0 then 0 else if i<=18 then 1 else 2
def rankCap (i : Nat) : Nat := if i=0 then 0 else if i<=18 then 19 else 51

def memberCode (i : Nat) : Nat :=
  memberCodeBlock (i/32) / 131072^(i%32) % 131072

def memberState (i : Nat) : Nat × Nat × Nat × Nat :=
  let z := memberCode i
  (z/6859+1,z/361%19,z/19%19,z%19)

def localRank (i b v : Nat) : Nat :=
  if i=0 then 0 else
  let mi := localIndexCode ((i-1)/32) / 1024^((i-1)%32) % 1024
  let ri := localMatrixCode mi / 2048^b % 2048
  localRowCode ri / 64^v % 64

def globalRank (a p f t b v : Nat) : Nat :=
  rankBase a p f t + localRank (rankIndex a p f t) b v

theorem local_rank_zero (b v : Nat) : localRank 0 b v=0 := by
  simp only [localRank,ite_true]

theorem local_rank_coarse_bound (i b v : Nat) : localRank i b v<=63 := by
  unfold localRank
  split
  · exact Nat.zero_le _
  · dsimp only
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem global_rank_coarse_bound (a p f t b v : Nat) :
    globalRank a p f t b v<=190 := by
  have hb : rankBase a p f t<128 := Nat.mod_lt _ (by decide)
  exact Nat.add_le_add (Nat.le_of_lt_succ hb)
    (local_rank_coarse_bound (rankIndex a p f t) b v)

theorem initial_rank_values (b v : Nat) :
    globalRank 8 3 8 11 b v=1 ∧ globalRank 8 5 13 13 b v=1 := by
  have h : rankBase 8 3 8 11=1 ∧ rankIndex 8 3 8 11=0 ∧
      rankBase 8 5 13 13=1 ∧ rankIndex 8 5 13 13=0 := by decide
  simp only [globalRank,h.1,h.2.1,h.2.2.1,h.2.2.2,local_rank_zero,Nat.add_zero,and_self]

#print axioms local_rank_zero
#print axioms local_rank_coarse_bound
#print axioms global_rank_coarse_bound
#print axioms initial_rank_values
end X07AdaptiveZeros.CoupledRank
'''.splitlines()
    out=OUT/'CoupledRankData.lean'
    out.write_text('\n'.join(ls)+'\n')
    result={'status':'SOURCE_GENERATED; finite rank decrease unverified',
            'source_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
            'bytes':out.stat().st_size,
            'global_sizes':[len(data['global_dictionary'][k]) for k in ['rows','matrices','slices']],
            'local_sizes':[len(data['local_rows']),len(data['local_matrices'])],
            'members':len(data['member_codes'])}
    (ROOT/'coupled_rank_data_registration.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()

