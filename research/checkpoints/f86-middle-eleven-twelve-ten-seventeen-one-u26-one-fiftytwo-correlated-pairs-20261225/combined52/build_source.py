import ast,json,pathlib,re,hashlib
P=pathlib.Path(__file__).resolve().parent
base=pathlib.Path('/workspace/scratch')
module='SeventeenOneU26OneFiftyTwoPairs2829'
name='same_u26_one_nine27_fiftytwo_pairs28_29'
def read(d,m):return (base/d/(m+'.lean')).read_text()
def rows(s,n):
 tail=s[s.index('def '+n+' :'):]
 return ast.literal_eval(tail[tail.index('['):tail.index(']')+1])
scalar=read('audit-seventeen-one-u26-one-nine27-scalar2829-0001','SeventeenOneU26OneNine27Scalar2829')
old=read('audit-seventeen-one-u26-one-nine27-transitions-0001','SeventeenOneU26OneNine27Transitions2829')
ten=read('audit-seventeen-one-u26-one-ten28-sixteen29-0001','SeventeenOneU26OneTen28SixteenRows29')
eleven=read('audit-seventeen-one-u26-one-eleven28-twenty29-0001','SeventeenOneU26OneEleven28TwentyRows29')
twelve=read('audit-seventeen-one-u26-one-twelve28-sixteen29-0001','SeventeenOneU26OneTwelve28SixteenRows29')
prior=rows(scalar,'allowedPairs')
sets={10:rows(ten,'TenSurvivors29'),11:rows(eleven,'ElevenTwentyRows29'),12:rows(twelve,'TwelveSurvivors29')}
current=[x for x in prior if (x[0][3],x[1]) in sets[x[0][0]]]
assert len(prior)==83 and len(current)==52
assert [sum(x[0][0]==u for x in current) for u in [10,11,12]]==[16,20,16]
def literal(xs):return '[\n'+',\n'.join('  '+repr(x).replace(' ','') for x in xs)+'\n]'
lit=literal(current)
imports='import SeventeenOneU26OneTen28SixteenRows29\nimport SeventeenOneU26OneEleven28TwentyRows29\nimport SeventeenOneU26OneTwelve28SixteenRows29\n'
opens='''open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Bounds29
open P196.Research.SeventeenOneU26OneNine27Transitions2829
open P196.Research.SeventeenOneU26OneTen28SixteenRows29
open P196.Research.SeventeenOneU26OneEleven28TwentyRows29
open P196.Research.SeventeenOneU26OneTwelve28SixteenRows29
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
'''
start=old.index('theorem same_u26_one_nine27_pairs28_29')
header=old[start:old.index(' := by',start)].replace('same_u26_one_nine27_pairs28_29',name).replace('∈ allowedPairs','∈ AllowedPairs52')
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
body=f'''  obtain ⟨hV30,hL32,hA28,hP28,hAl29,hPl29,hRelation,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 {args}
  have hTen := same_u26_one_ten28_sixteen_rows29 {args}
  have hEleven := same_u26_one_eleven28_twenty_rows29 {args}
  have hTwelve := same_u26_one_twelve28_sixteen_rows29 {args}
  obtain ⟨_,_,_,_,hUlo,hUhi,_,_,_,_,_,_,_,_⟩ :=
    same_u26_one_nine27_descending {args}
  have hModes : U 28 = 10 ∨ U 28 = 11 ∨ U 28 = 12 := by omega
  refine ⟨hV30,hL32,hA28,hP28,hAl29,hPl29,hRelation,?_⟩
  rw [← filter_exact]
  apply List.mem_filter.mpr
  refine ⟨hPairs,?_⟩
  rcases hModes with hMode | hMode | hMode
  · simpa [keep,hMode] using hTen hMode
  · simpa [keep,hMode] using hEleven hMode
  · simpa [keep,hMode] using hTwelve hMode
'''
source=imports+'\nnamespace P196.Research.'+module+'\n'+opens+'\ndef AllowedPairs52 : List (Row × Row) := '+lit+'''\n
private def keep (p : Row × Row) : Bool :=
  if p.1.1 = 10 then decide ((p.1.2.2.2.1,p.2) ∈ TenSurvivors29)
  else if p.1.1 = 11 then decide ((p.1.2.2.2.1,p.2) ∈ ElevenTwentyRows29)
  else decide ((p.1.2.2.2.1,p.2) ∈ TwelveSurvivors29)

private theorem filter_exact : allowedPairs.filter keep = AllowedPairs52 := by decide

'''+header+' := by\n'+body+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
audit='import '+module+'\n'+opens+'open P196.Research.'+module+'\n\n'+header.replace('theorem '+name,'example',1).replace('∈ AllowedPairs52','∈ '+lit)+' := by\n  exact '+name+' '+args+'\n\n#print axioms P196.Research.'+module+'.'+name+'\n'
P.joinpath(module+'.lean').write_text(source)
P.joinpath(module+'Audit.lean').write_text(audit)
P.joinpath('EXACT_ROW_REDUCTION.json').write_text(json.dumps({'prior_pairs':83,'current_pairs':52,'per_U28':{'10':16,'11':20,'12':16},'all_current_pairs':current,'removed_pairs':[x for x in prior if x not in current],'scope':'Necessary correlated rows under the complete SAME A/P/U and actual Q/B/C/D hypotheses; no realizability or self-propagation assertion.'},indent=2)+'\n')
runner=(base/'audit-seventeen-one-u26-one-twelve28-sixteen29-0001/verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneTwelve28SixteenRows29'","module = '"+module+"'")
deps=[('audit-seventeen-one-u26-one-ten28-sixteen29-0001','SeventeenOneU26OneTen28SixteenRows29','66d08d57285b71fcc14da3318b5c6908ce591ef133a940a1da05bca9ca6133b3'),('audit-seventeen-one-u26-one-eleven28-twenty29-0001','SeventeenOneU26OneEleven28TwentyRows29','3c8109079a0268955d92f73329ef1fc03b4eac5dcb291bf92f6955768fd213f9'),('audit-seventeen-one-u26-one-twelve28-sixteen29-0001','SeventeenOneU26OneTwelve28SixteenRows29','ddf2430d51eb34236aa6fe8dc44ddb6eaa5ddf0211650e930b0a81901e54d8f3')]
extra=''
for d,m,h in deps:
 q=base/d/(m+'.olean');assert hashlib.sha256(q.read_bytes()).hexdigest()==h
 extra+='dependency_objects['+repr(str(q))+'] = '+repr(h)+'\n'
needle='for path, expected in dependency_objects.items():'
assert runner.count(needle)==1
runner=runner.replace(needle,extra+needle)
runner=runner.replace('os.pathsep.join([str(root),','os.pathsep.join([str(root),'+','.join(repr(str(base/d)) for d,_,_ in deps)+',',1)
P.joinpath('verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'pairs':len(current),'public_hypotheses_unchanged':True}))
