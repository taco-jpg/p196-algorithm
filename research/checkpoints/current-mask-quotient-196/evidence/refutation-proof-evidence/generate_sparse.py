from pathlib import Path
import json,hashlib
ROOT=Path('/tmp/p196-r532');OUT=ROOT/'lean/P196/FoldedDFAMonitor';E=ROOT/'refutation-proof-evidence';S=ROOT/'native/search/cegis_depth3_length11'
def word(s):return ([ord(c)-97 for c in s[:-1]],None if s[-1]=='A' else 2*(ord(s[-1])-66))
def leanword(w):
 p,c=w;return '⟨['+','.join(map(str,p))+'], '+('none' if c is None else 'some '+str(c))+'⟩'
def step(w):
 p,c=w;a=p+([] if c is None else [c])+p[::-1];ds=[];carry=0
 for x in a:x+=carry;ds.append(x%10);carry=x//10
 if carry:ds.append(carry)
 k=len(ds)//2
 return ([ds[i]+ds[-1-i] for i in range(k)],None if len(ds)%2==0 else 2*ds[k])
def fetch_rows(path,wanted):
 rows={}
 with path.open() as f:
  n=int(next(f))
  for i,line in enumerate(f):
   if i in wanted:
    vs=list(map(int,line.split()));assert len(vs)==20
    rows[i]={'line_number':i+2,'literal_row':vs,'raw_line':line.rstrip('\n')}
    if len(rows)==len(wanted):break
 assert len(rows)==len(wanted)
 return n,rows

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
manifest={'scope':'Only literal sparse transition records are kernel checked; full matrix identity and extraction are native evidence. Every completion of the records is excluded.','cases':[]}
for index in [37,38,39]:
 name=f'Round{index:03}';rp=S/f'round{index:03}.replay.json';data=json.loads(rp.read_text());matrix=S/f'round{index:03}.saturated.dfa'
 assert sha(matrix)==data['product_sha256']
 actual=word(data['substitutions'][0]['from_word']);bad=word(data['path'][0]);n=data['product_states']
 states=[0,0];traces=[[],[]];edge_data={};row_bindings={}
 for depth in range(max(len(actual[0]),len(bad[0]))):
  wanted={states[k] for k,prefix in enumerate([actual[0],bad[0]]) if depth<len(prefix)}
  m,rows=fetch_rows(matrix,wanted);assert m==n;row_bindings.update(rows)
  for k,prefix in enumerate([actual[0],bad[0]]):
   if depth>=len(prefix):continue
   s=states[k];letter=prefix[depth];target=rows[s]['literal_row'][letter+1]
   assert 0<=letter<19 and 0<=target<n
   edge_data[s,letter]=target;traces[k].append((letter,target));states[k]=target
 assert states[0]==states[1]==data['substitutions'][0]['state']
 chain=[];cur=bad
 for i in range(data['distance']):cur=step(cur);chain.append(cur)
 edges=sorted((s,x,t) for (s,x),t in edge_data.items())
 tr=lambda t:'['+','.join('('+str(a)+','+str(b)+')' for a,b in t)+']'
 replacements={'ROUND':name,'MATRIX_SHA':data['product_sha256'],'EDGE_DATA':'['+','.join('⟨'+','.join(map(str,e))+'⟩' for e in edges)+']','ACTUAL_WORD':leanword(actual),'BAD_WORD':leanword(bad),'LEFT_TRACE':tr(traces[0]),'RIGHT_TRACE':tr(traces[1]),'BAD_STEPS':'[\n'+',\n'.join('  '+leanword(w) for w in chain)+']','STATE_COUNT':str(n)}
 text=(E/'sparse_template.lean.in').read_text()
 for k,v in replacements.items():text=text.replace(k,v)
 module='CurrentMaskRefutations'+name+'.lean';(OUT/module).write_text(text)
 record={'round':index,'state_count':n,'actual_index':data['actual_index'],'actual':data['substitutions'][0]['from_word'],'alias':data['path'][0],'forbidden_distance':data['distance'],'matrix':str(matrix),'matrix_sha256':sha(matrix),'replay':str(rp),'replay_sha256':sha(rp),'edges':edges,'source_row_bindings':row_bindings,'left_trace':traces[0],'right_trace':traces[1],'lean_module':'P196.FoldedDFAMonitor.'+module[:-5],'lean_source_sha256':sha(OUT/module)}
 manifest['cases'].append(record)
(E/'sparse_generation.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'generated':len(manifest['cases']),'edges':[x['edges'] for x in manifest['cases']]}))
