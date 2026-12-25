import hashlib,json,pathlib,re
P=pathlib.Path('/workspace/scratch/ab208c869d0b/research_cache/incoming_eighth')
s=(P/'ElevenSixFourteenIncomingEighth.lean.txt').read_text()
a=(P/'ImportedAudit.lean.txt').read_text()
p=(P.parent/'incoming_seventh/ElevenSixFourteenIncomingSeventh.lean.txt').read_text()
checks=[]
def check(label,ok):
    checks.append({'check':label,'pass':bool(ok)})
    if not ok: raise AssertionError(label)
def pin(x):return {'bytes':len(x.encode()),'sha256':hashlib.sha256(x.encode()).hexdigest()}
def header(text,name):return re.search(r'(?m)^theorem '+re.escape(name)+r'\n(.*?) := by',text,re.S).group(1)
def norm(x):return re.sub(r'\s+','',x)
check('source identity',pin(s)=={'bytes':15011,'sha256':'55127ffad4dd216f6e249b5a7b0820591af6143f65e27b73d500146282233354'})
check('full3 audit identity',pin(a)=={'bytes':4024,'sha256':'5e6c458f5334deb2ffdfe8ddb9f0cb6c6239112ffa29f0a3d98a2797d9c7ec8f'})
check('incoming parent identity',pin(p)=={'bytes':13879,'sha256':'7b1a9f9e713b72f9f50d6e6e2225a8325ebb1b32a7a19cfbf8d8c557ab08b482'})
names=['physical_three_growths_eighth','actual196_same_predecessors_eighth','actual196_eighth_restriction']
check('exact public endpoint set',re.findall(r'(?m)^theorem (\w+)',s)==names)
examples=re.findall(r'(?m)^example\n(.*?) :=\n',a,re.S)
check('three complete audit examples',len(examples)==3)
for name,example in zip(names,examples):check('full exact intended type '+name,header(s,name)==example)
check('sole incoming parent import',re.findall(r'(?m)^import (\S+)',s)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh'])
check('full axiom audit set',re.findall(r'(?m)^#print axioms (\S+)',a)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth.'+n for n in names])
for token in ['sorry','admit','axiom','unsafe','native_decide','by_contra']:
    check('no forbidden executable token '+token,re.search(r'(?m)^\s*(?:private\s+)?'+token+r'\b',s) is None and (token in ['axiom'] or re.search(r'\b'+token+r'\b',s) is None))
for n in names[1:]:
    params=header(s,n).rsplit(' :\n',1)[0]
    check('no future/palindrome/age premise '+n,all(x not in params for x in ['Palindrome','nextColumns','carry ','ht','Middle','Rank','t+']))
for old,new in [('physical_three_growths_seventh','physical_three_growths_eighth'),('actual196_same_predecessors_seventh','actual196_same_predecessors_eighth')]:
    old_conc=header(p,old).rsplit(' :\n',1)[1]
    new_conc=header(s,new).rsplit(' :\n',1)[1]
    check('entire parent conclusion retained '+new,norm(new_conc).startswith('('+norm(old_conc)+')∧'))
check('parent SAME supplied rows reused','t f a e d F A E L hf ha he hd hL hcurrent' in s)
check('bounded actual transition maps retained',all(z in s for z in ['hfa : ∀ i, i < A','hae : ∀ i, i < E','heu : ∀ i, i < E+1']))
check('current-only wrapper constructs canonical predecessors',s.count('canonical_exists (orbit 196 (t-')==3)
check('canonical age derived internally','have ht3 : 3 ≤ t := by omega' in s and 'DecimalWidthGrowth.numeric196_width_bounds t' in s)
check('internal F7 reflection excludes boundary','have hFexact : F = 7 := by omega' in s and 'change f 6 = f 0 at hs' in s)
check('final width lower bound derived from actual predecessor width','have hLF : L = F+3 := hprevious.1' in s and '11 ≤ L ∧ (columnSum d L 7 ≤ 2 ∨ columnSum d L 7 = 9)' in s)
findings=[
 {'claim':'u6=9 forces e6=9','basis':'Parent 9<=e6<=13 and u6=e6 mod10.'},
 {'claim':'a6=13','basis':'The actual growth equation gives output(a,6)+back(a,6)=5. Parent a5=14, low(a,6)=back(a,5)=1, the oldest transition gives a6>=5, and parent a6<=16. The low and reflected carry equations eliminate a6<=9 and determine13.'},
 {'claim':'f6 is7 or16','basis':'For either retained f5=6 or15, the SAME transition yields f6+back(f,6)=7+10*low(f,7). The actual reflected recurrence and carry-bit bounds force precisely7 or16.'},
 {'claim':'F>=8 internally','basis':'If F=7, admissible reflection equates f6 with f0=18, contradicting the two forced values.'},
 {'claim':'6<=a7<=17 and9<=e7<=12','basis':'The index7 growth identities use the SAME rows. f6=7/16 and back(f,6) give the a7 corridor; back(e,7)=1 gives e7>=9. a6=13, low(a,7)=back(a,6)=1, and the actual low/reflected equations give e7<=12.'},
 {'claim':'u7=e7 mod10 and u7<=2 or u7=9','basis':'e6=9, low(e,7)=0, back(e,6)=back(e,7)=1 cancel the index7 growth identity to u7=output(e,7). The e7 corridor yields the exact residue alternatives.'},
 {'claim':'full3 uses SAME physical/canonical rows','basis':'No independently substituted predecessor, future clock, palindrome, first-hit, or external age hypothesis appears. Both broad endpoints retain the complete parent conclusion; the current-only wrapper constructs actual canonical predecessors and derives11<=L.'}
]
out={'schema':'p196-root-incoming-eighth-independent-source-review-v1','status':'PASS_STATIC_SOURCE_API_FULL3_NOT_NATIVE_ACCEPTANCE','reviewer':'root','author':'direct196_frontier','source':pin(s),'audit':pin(a),'parent_source':pin(p),'parent_owner':'f9b937980168491933be13ba9127deeffc5c5be5','parent_status':'SOURCE_REVIEWED_PENDING_ORIGINAL_NATIVE_GATE','checks':checks,'check_count':len(checks),'mathematical_findings':findings,'new_native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'p196_status':'UNRESOLVED','limitation':'Static source/API review only. Parent and target original compile, same-object official replay, and full type/axiom audits are required.'}
raw=json.dumps(out,indent=2)+'\n';(P/'root_source_review.json').write_text(raw);print(json.dumps({'status':out['status'],'checks':len(checks),**pin(raw)}))
