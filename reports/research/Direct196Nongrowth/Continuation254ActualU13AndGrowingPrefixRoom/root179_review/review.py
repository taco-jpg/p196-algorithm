#!/usr/bin/env python3
"""Independent portable source/API/math DATA review and leaf-input adapters."""
import argparse, ast, base64, hashlib, json, re, zlib
from pathlib import Path
PREFIX='research/checkpoints/serotine90-zero-gap-predecessor/spatial-seven-nine-ten/'
FOUNDATION='P196.Foundations.LychrelDigitSums'
REVIEWER_HISTORY={'bytes': 98893, 'sha256': '4b85e642c24a764b15bf3a94a463eb1f76adb9cfde657dae368177a6e0d47d1d', 'git_blob': '3fc93b3f815233aabc4d1c9441073fec71e26d86'}
TARGETS=[('P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming','nongrowing_spatial_seven_nine_ten_predecessors',9),('P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample','admissible_seven_nine_ten_outside_four_cases',0)]
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def pins(d):return {'bytes':d['bytes'],'sha256':d['sha256'],'git_blob':d.get('git_blob',d.get('computed_git_blob'))}
def compact(x):
    if isinstance(x,str) and len(x)>700:return {'whole_retained_body':pin(x)}
    if isinstance(x,dict):return {k:compact(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [compact(v) for v in x]
    return x
def header(s,name):
    a=s.index('theorem '+name);return s[a:s.index(' := by',a)]
def signature(h,name):return h[len('theorem '+name):].strip()
def arguments(sig):
    result=[];depth=0;start=0
    for j,c in enumerate(sig):
        if c=='(':
            if depth==0:start=j
            depth+=1
        elif c==')':
            depth-=1
            if depth==0:result.extend(sig[start+1:j].split(':',1)[0].strip().split())
        elif c==':' and depth==0:return result,sig[j+1:].strip()
    raise ValueError('no public result boundary')
def imports(s):return [x for line in re.findall(r'(?m)^import (.+)$',s) for x in line.split()]
def clean(s):return re.sub(r'--[^\n]*','',re.sub(r'/\-.*?\-/','',s,flags=re.S))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('inputs');ap.add_argument('output');a=ap.parse_args();out=Path(a.output);out.mkdir(parents=True,exist_ok=True)
    envelope_raw=Path(a.inputs).read_bytes();env=json.loads(envelope_raw);compressed=base64.b64decode(env['data']);raw=zlib.decompress(compressed);data=json.loads(raw);fs=data['files'];checks=[]
    def ck(n,b,e=None):
        d={'check':n,'pass':bool(b)}
        if e is not None:d['evidence']=compact(e)
        checks.append(d)
        if not b:raise AssertionError(json.dumps(d,ensure_ascii=False))
    def eq(n,x,y):ck(n,x==y,{'actual':x,'expected':y})
    def body(n):return fs[n]['content']
    def obj(n):return json.loads(body(n))
    eq('envelope schema',env['schema'],'p196-complete-inputs-zlib-base64-v1');eq('whole compressed inputs',pin(compressed),env['compressed']);eq('whole expanded inputs',pin(raw),env['uncompressed'])
    eq('source-only collection operations',data['operations'],{'new_native':0,'provider_original_acquisitions':0,'refs':0,'new_assignment_searches':0})
    eq('complete input body count',len(fs),28)
    for n,f in fs.items():eq('entire input '+n,pin(f['content']),pins(f))
    index=obj('INDEX.json');eq('genuine source index',pin(body('INDEX.json'))['git_blob'],'33fe01e7458f9902efcf2e64c0c82d6ff3995e30');eq('original source-only status',index['status'],'SOURCE_ONLY_UNCOMPILED')
    eq('exact two target scopes',index['scope'],{'new_modules':2,'full_endpoints':2,'explicit_arguments':9,'arities':[9,0]})
    for key in ['native','runtime','base_commit','activation']:eq('no invented original '+key,index[key],None)
    eq('index no native/provider/ref operations',index['operations'],{'native':0,'provider':0,'refs':0})
    eq('all declared publication rows retained',len(index['publication_rows']),15)
    for row in index['publication_rows']:
        name=row['path'][len(PREFIX):];eq('publication exact member '+name,pins(fs[name]),pins(row));ck('member actually fetched '+name,fs[name]['genuine_blob_fetched']);eq('regular file mode '+name,[row['mode'],row['type']],['100644','blob'])
    foundation=body('context/Foundation.lean.txt');eq('accepted exact Foundation source',pin(foundation),{'bytes':218799,'sha256':'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57','git_blob':'8a865176625283648a8a20dd2411ed77670eb0a2'})
    author_input=obj('CompleteInput.json');eq('embedded author Foundation is exact',author_input['foundation']['body'],foundation)
    api=obj('API.json');types=obj('PublicTypes.json');closure=obj('ImportClosure.json');inverse=obj('CompleteInverse.json');correction=obj('FourCaseCorrection.json');author=obj('SourceChecks.json')
    eq('author result remains separate PASS',[author['status'],author['check_count'],author['failed_count']],['PASS',197,0])
    endpoints=[];sources=[];audits=[];adapter_files=[]
    for i,(module,name,arity) in enumerate(TARGETS):
        target=index['source_targets'][i];sr=target['source']['path'][len(PREFIX):];ar=target['audit']['path'][len(PREFIX):];s=body(sr);audit=body(ar);h=header(s,name);sig=signature(h,name);args,result=arguments(sig);full=module+'.'+name
        sources.append(s);audits.append(audit)
        eq('target module '+str(i),target['module'],module);eq('target full name '+str(i),target['name'],full);eq('explicit arity '+str(i),len(args),arity)
        eq('literal Foundation-only import '+module,imports(s),[FOUNDATION]);eq('sole target audit import '+module,imports(audit),[module])
        eq('exact declaration namespace '+module,re.findall(r'(?m)^namespace (.+)$',s),[module]);eq('exact namespace close '+module,re.findall(r'(?m)^end (.+)$',s),[module])
        eq('single public proof endpoint '+module,re.findall(r'(?m)^theorem (\w+)',s),[name]);eq('definition versus theorem scope '+module,re.findall(r'(?m)^def (\w+)',s),[] if i==0 else ['counterexampleColumns'])
        eq('complete header API binding '+module,h,api['targets'][i]['full_header']);eq('complete header type binding '+module,h,types['full_types'][i]['header']);eq('complete source type binding '+module,sig,types['full_types'][i]['type'].strip());eq('complete result API binding '+module,result,api['targets'][i]['full_result'].strip());eq('complete result type binding '+module,result,types['full_types'][i]['result'].strip())
        eq('all explicit API arguments '+module,args,api['targets'][i]['arguments']);eq('all explicit type arguments '+module,args,types['full_types'][i]['arguments'])
        ah=audit[re.search(r'(?m)^example\b',audit).start():audit.index(' := by',re.search(r'(?m)^example\b',audit).start())];eq('full literal audit type '+module,ah,h.replace('theorem '+name,'example',1))
        eq('exact axiom query source '+module,re.findall(r'(?m)^#print axioms (.+)$',s),[name]);eq('exact axiom query audit '+module,re.findall(r'(?m)^#print axioms (.+)$',audit),[full])
        aptext=audit[audit.index(' := by')+len(' := by'):audit.index('\n#print axioms')].strip().split();eq('whole direct audit application '+module,aptext,['exact',('@' if i==0 else '')+full]+args)
        for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:eq('retained strict source option '+module+' '+option,s.count(option),1)
        for label,text in [('source',s),('audit',audit)]:
            c=clean(text);ck('no holes/custom axioms/native shortcuts '+module+' '+label,not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|(?m:^\s*(?:axiom|opaque)\s)',c));ck('no hidden section variables '+module+' '+label,not re.search(r'(?m)^\s*(?:variable|variables|parameter|parameters)\s',c))
        eq('canonical source path matches module '+module,target['source']['canonical_path'],'lean/'+module.replace('.','/')+'.lean')
        endpoint={'name':name,'fully_qualified_name':full,'argument_count':arity,'argument_names':args,'complete_public_header':h,'source_type':sig,'full_expanded_type':sig,'audit_example':audit[re.search(r'(?m)^example\b',audit).start():audit.index('\n#print axioms')].rstrip()+'\n','complete_literal_audit':audit}
        endpoints.append(endpoint)
        meta={'schema':'p196-reviewed-complete-leaf-endpoints-v1','status':'SOURCE_ONLY_NATIVE_PENDING','module':module,'source':pin(s),'audit':pin(audit),'imports':imports(s),'full_endpoint_count':1,'endpoints':[endpoint],'data_definitions':api['definitions'] if i==1 else [],'axiom_policy':'Only standard axioms allowed at future native verification; no observed native axiom result yet.'}
        metatext=json.dumps(meta,ensure_ascii=False,indent=2)+'\n';folder='classifier' if i==0 else 'counterexample'
        packet={'schema':'p196-source-leaf-input-adapter-v1','status':'SOURCE_ONLY_NATIVE_PENDING','author':'Root179','adapter_author':'direct196_frontier','module':module,'source_path':'SOURCE.lean.txt','audit_path':'ImportedAudit.lean.txt','source':pin(s),'audit':pin(audit),'endpoints':pin(metatext),'full_endpoint_count':1,'endpoint_argument_counts':[arity],'origin_index':pins(fs['INDEX.json']),'origin_source_path':target['source']['path'],'origin_audit_path':target['audit']['path'],'qualification':'Only source-input layout/metadata adapter. Source and audit bytes are exact. Root supplies source owner, admitted Foundation provider, independent review and activation separately. No native/ref action; the corroborating eleven-input classifier is not an import.'}
        for filename,text in [('SOURCE.lean.txt',s),('ImportedAudit.lean.txt',audit),('ENDPOINTS.json',metatext),('SOURCE_PACKET.json',json.dumps(packet,ensure_ascii=False,indent=2)+'\n')]:
            adapter_files.append({'path':folder+'/'+filename,**pin(text),'content':text,'individual_git_blob_created_by_reviewer':False})
        eq('adapter exact source/audit '+module,[packet['source'],packet['audit']],[pins(fs[sr]),pins(fs[ar])]);eq('adapter full-one endpoint count '+module,len(meta['endpoints']),1);eq('adapter arity including closed0 '+module,meta['endpoints'][0]['argument_count'],arity)
    eq('exact original unrestricted9 names',endpoints[0]['argument_names'],['q','L','i','hq','hi','hNG','h0','h1','h2'])
    eq('closed counterexample has no assumptions',endpoints[1]['argument_names'],[])
    h=endpoints[0]['complete_public_header'];s=sources[0]
    rhs=[[int(x) for x in row.split(',')] for row in re.findall(r'=\s*\[([0-9,\s]+)\]',h)]
    eq('six complete triple/low/back array groups',len(rhs),18)
    rows=[{'coeff':rhs[j],'low':rhs[j+1],'high':rhs[j+2]} for j in range(0,18,3)]
    expected=[{'coeff':[3,9,15],'low':[0,0,0,1],'high':[0,1,1,0]},{'coeff':[3,14,14],'low':[0,0,1,1],'high':[0,1,1,1]},{'coeff':[13,14,4],'low':[0,1,1,0],'high':[1,1,0,1]},{'coeff':[3,4,15],'low':[1,0,0,1],'high':[0,0,1,0]},{'coeff':[13,4,5],'low':[1,1,0,0],'high':[1,0,0,0]},{'coeff':[13,9,4],'low':[1,1,1,0],'high':[1,0,0,1]}]
    eq('all source rows and every actual carry',rows,expected)
    eq('correction includes the exact six source rows',[{k:r[k] for k in ['coeff','low','high']} for r in correction['true_necessary_local_rows']],rows)
    local_result=obj('local_arithmetic_result.json');eq('retained author rows without rerunning its enumeration',[{k:r[k] for k in ['coeff','low','high']} for r in local_result['rows']],rows)
    for i,r in enumerate(rows):
        x,lo,hi=r['coeff'],r['low'],r['high'];ck('row'+str(i)+' dimensions',len(x)==3 and len(lo)==len(hi)==4)
        ck('row'+str(i)+' coefficient/actual-bit bounds',all(0<=z<=18 for z in x) and all(z in [0,1] for z in lo+hi))
        for j,emitted in enumerate([7,9,10]):
            eq('row'+str(i)+' low recurrence at'+str(j),lo[j+1],(x[j]+lo[j])//10)
            eq('row'+str(i)+' reflected recurrence at'+str(j),hi[j],(x[j]+hi[j+1])//10)
            eq('row'+str(i)+' exact emission at'+str(j),emitted+10*(lo[j+1]+hi[j]),2*x[j]+lo[j]+hi[j+1])
        eq('row'+str(i)+' seven complement',lo[0]+hi[1],1);eq('row'+str(i)+' first paired carry',lo[1],hi[0]);eq('row'+str(i)+' nine complement',lo[1]+hi[2],1);eq('row'+str(i)+' ten matching inner carry',lo[2],hi[3]);eq('row'+str(i)+' ten paired carry',lo[3],hi[2])
        m=hi[0]
        if x[1]==9:
            eq('wrap actual family '+str(i),r,{'coeff':[3+10*m,9,15-11*m],'low':[m,m,m,1-m],'high':[m,1-m,1-m,m]})
        else:
            n=hi[1];eq('normal actual family '+str(i),r,{'coeff':[3+10*m,4+10*n,15-n-10*m],'low':[1-n,m,n,1-m],'high':[m,n,1-m,n]})
    states=list(re.finditer(r'have hState :\s*(.*?) := by omega',s,re.S));eq('six complete deductive proof branches',len(states),6)
    for i,(m,row_index) in enumerate(zip(states,[0,1,2,3,5,4])):
        vals=[int(x) for x in re.findall(r'= (\d+)',m.group(1))];row=rows[row_index]
        eq('deductive hState complete values '+str(i),vals,row['coeff']+row['low'][1:]+row['high'][1:])
        suffix=s[m.end():states[i+1].start() if i+1<len(states) else s.index('\n#print axioms')]
        eq('correct disjunction arm '+str(i),suffix.count('apply Or.inr'),row_index)
        eq('correct terminal injection '+str(i),suffix.count('apply Or.inl'),0 if row_index==5 else 1)
        ck('same actual endpoint bit hypotheses '+str(i),'[hA,hl1,hl2,hl3]' in suffix and '[hB,hh1,hh2,hh3]' in suffix)
    eq('four initial-bit cases split without restriction',s.count('rcases hLowCases with hA | hA'),1);eq('both low-bit branches retain both high bits',s.count('rcases hHighCases with hB | hB'),2);eq('both equal-cut cases retain middle-nine alternative',s.count('by_cases hNine : q (i+1) = 9'),2)
    eq('eight actual carry bounds',s.count(':= carry_bounded'),8)
    for j,idx in enumerate(['i','(i+1)','(i+2)']):
        ck('same Foundation cell '+str(j),'same_nongrowing_cell_balance q L '+idx+' hq (by omega) hNG' in s);ck('same emitted target '+str(j),'rw [h'+str(j)+'] at hEmit'+str(j) in s)
    ck('only interior room supplied','(hi : i+2 < L)' in h and '0 < i' not in h and 'i+3 < L' not in h)

    peer=obj('corroboration/REVIEW.json');oldsource=body('corroboration/Source.lean.txt')
    eq('independent11 review exact identity',pin(body('corroboration/REVIEW.json'))['git_blob'],'adf655c8b9070c096fbcafba2696cd3d868f7ebe')
    eq('independent11 source authority',pin(oldsource),peer['source']);eq('independent11 exact source identity',pin(oldsource)['git_blob'],'16e3f8085ab69721ce82af089fa87f31c7fc8fd4')
    eq('independent11 completed source review',[peer['status'],peer['check_count'],peer['finding_count']],['PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY',231,20])
    eq('independent11 full audit authority',pin(body('corroboration/ImportedAudit.lean.txt')),peer['audit'])
    eq('corroborating full packet exact',pin(body('corroboration/SOURCE_PACKET.json'))['git_blob'],'98dc6167e3f1e757d6b9b36fa8b88550f330dfba')
    table=oldsource[oldsource.index('def SevenNineTenRows'):oldsource.index('private theorem seven_column')]
    nums=[int(x) for x in re.findall(r'=\s*(\d+)',table)];eq('independent source retains all66 values',len(nums),66)
    oldrows=[{'coeff':nums[i:i+3],'low':nums[i+3:i+7],'high':nums[i+7:i+11]} for i in range(0,66,11)]
    eq('six physical profiles equal modulo order',sorted(json.dumps(x,sort_keys=True) for x in oldrows),sorted(json.dumps(x,sort_keys=True) for x in rows))
    eq('all existing review rows agree with literal11 source',[{'coeff':x['g'],'low':x['a'],'high':x['b']} for x in peer['declared_rows_only']],oldrows)
    for x in ['(hgf : ∀ j, j<G → nextColumns g G j=f j)','(hRoom : v+2<G)','(hSeven : f v=7)','(hNine : f (v+1)=9)','(hTen : f (v+2)=10)']:ck('exact11 to9 pointwise bridge '+x,x in oldsource)
    ck('corroborating module never imported',all('ElevenFiveFourNongrowingSevenNineTenPreimage' not in imports(x) for x in sources))

    copy=inverse['literal_copies'][0];donor=body('context/Donor.lean.txt');eq('one literal private copy',len(inverse['literal_copies']),1);eq('whole donor source identity',pin(donor),pins(copy['donor']['identity']));eq('whole donor body readback',donor,copy['donor']['body']);eq('direct immutable donor identity',pin(donor)['git_blob'],'6a15c7442fd763eda6f36d9e4be8391eb83ba2dc')
    text=copy['text'];eq('exact donor copy span',donor[copy['donor']['start']:copy['donor']['start']+copy['characters']],text);eq('exact target copy span',s[copy['target']['start']:copy['target']['start']+copy['characters']],text)
    eq('only one private classifier helper',re.findall(r'(?m)^private theorem (\w+)',s),['same_nongrowing_cell_balance'])
    for expr in ['folded_carry_transition u U i hi hu.2.2.2.1','next_column_no_overflow u U i hi hu.2.2.2.1 hNG','rw [hIndex] at hHigh hEmit','exact ⟨hLow, hHigh, hEmit⟩']:ck('exact Foundation composition '+expr,expr in text)
    for name in ['carry_bounded','folded_carry_transition','next_column_no_overflow']:
        ck('public Foundation supplier '+name,('theorem '+name+' ') in foundation)
    ck('Foundation actual admissibility bound/symmetry/center','0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18)' in foundation and '(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)' in foundation)
    eq('nine complete creation records',len(inverse['creations']),9)
    for x in inverse['creations']:
        n=x['path'][len(PREFIX):];eq('creation begins absent '+n,x['before'],'');eq('creation full body '+n,x['after'],body(n));eq('creation exact pin '+n,pins(x['after_identity']),pins(fs[n]))
    eq('two complete header transforms',len(inverse['header_transforms']),2)
    for i,x in enumerate(inverse['header_transforms']):eq('full source-header transform '+str(i),x['source_header'],endpoints[i]['complete_public_header']);eq('full audit-header transform '+str(i),x['audit_header'],x['source_header'].replace(x['edit']['before'],x['edit']['after'],1))
    # Fixed finite counterexample only; no assignment search or orbit exploration.
    cex=sources[1];q=[int(x) for x in re.search(r':= \[([0-9,]+)\]\.getD i 0',cex).group(1).split(',')];L=len(q);carry=[0]
    for x in q:carry.append((x+carry[-1])//10)
    digits=[(x+carry[j])%10 for j,x in enumerate(q)];nxt=[digits[j]+digits[L-1-j] for j in range(L)]
    eq('fixed whole finite row',q,[3,9,15,0,15,9,3]);ck('positive width',L>0);ck('positive outside coefficient',q[0]>0)
    for j,x in enumerate(q):ck('admissibility bound '+str(j),x<=18);eq('actual symmetry '+str(j),x,q[L-1-j])
    eq('only actual center index',[j for j in range(L) if j==L-1-j],[3]);eq('actual center even',q[3]%2,0);ck('same spatial room',0+2<L)
    eq('actual complete carry vector',carry,[0,0,0,1,0,1,1,0]);eq('actual nongrowth',carry[L],0);eq('actual three output coefficients',nxt[:3],[7,9,10]);eq('actual complete next row',nxt,[7,9,10,2,10,9,7])
    eq('counterexample is first silent-nine profile',{'coeff':q[:3],'low':carry[:4],'high':[carry[L-j] for j in range(4)]},rows[0])
    excluded=correction['four_case_proposal'];eq('exact rejected four rows',excluded,[[3,14,14],[13,14,4],[3,4,15],[13,4,5]])
    for row in excluded:ck('fixed counterexample differs from '+str(row),q[:3]!=row)
    for token in ['Admissible 7 counterexampleColumns','carry counterexampleColumns 7 = 0','[0,0,0,1,0,1,1,0]','¬ ([counterexampleColumns']:ck('complete closed proof retains '+token,token in endpoints[1]['complete_public_header'])
    eq('two full seven-index proof cases',cex.count('rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl'),2);ck('center proof exact index','have hIndex : j = 3 := by omega' in cex);ck('ordinary kernel decisions only','decide' in clean(cex) and 'native_decide' not in clean(cex))
    eq('all reported finite carry calculations',local_result['physical']['carry'],carry);eq('all reported normalized digits',local_result['physical']['digits'],digits);eq('all reported next coefficients',local_result['physical']['output'],nxt)
    seed_digits=local_result['physical']['source_digits_low_first'];eq('finite decimal realization coefficients',[seed_digits[j]+seed_digits[L-1-j] for j in range(L)],q);seed=sum(x*10**j for j,x in enumerate(seed_digits));reverse=int(str(seed)[::-1]);value=sum(x*10**j for j,x in enumerate(digits));eq('fixed decimal realization values',[seed,reverse,value],[3990600,60993,4051593]);eq('fixed decimal reverse-add equality',seed+reverse,value)
    ck('no actual196 occurrence in public closed proof','orbit' not in clean(cex) and 'Canonical' not in endpoints[1]['complete_public_header']);ck('explicit no-occurrence qualification','No occurrence or global exclusion claim' in index['qualification'])
    # Runtime compatibility is source/API binding only, not new native execution.
    ctrl=obj('context/control');receipt=obj('context/runtime_receipt');manifest=obj('context/runtime_manifest');runtime=data['runtime_binding']
    eq('exact original Runtime36 control',pin(body('context/control'))['git_blob'],'7fc407c66850c87e064884a8818a0335fde26683')
    eq('exact runtime receipt binding',pin(body('context/runtime_receipt'))['sha256'],ctrl['runtime']['export_receipt_sha256']);eq('exact runtime manifest binding',pin(body('context/runtime_manifest'))['sha256'],ctrl['runtime']['manifest_sha256']);eq('receipt/manifest identity',receipt['manifest_sha256'],pin(body('context/runtime_manifest'))['sha256'])
    for k,field in [('compiler','lean_sha256'),('checker','checker_sha256')]:eq('retained accepted executable observation '+k,runtime['executables'][k]['sha256'],ctrl['runtime'][field]);eq('receipt executable binding '+k,receipt[field],ctrl['runtime'][field]);eq('manifest executable binding '+k,manifest[field],ctrl['runtime'][field])
    std=[x for x in manifest['files'] if x['path']=='runtime/toolchain/lib/lean/Std.olean'];eq('Std single exact manifest object',len(std),1);eq('exact Std object digest',std[0]['sha256'],'7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1')
    observations=runtime['foundation_provider_observations'];eq('complete Foundation source/object/trace observations',len(observations),3)
    for suffix,expected in [('lean','8a865176625283648a8a20dd2411ed77670eb0a2'),('olean','63f80c5d3211e3835241337b7622593246519fb3'),('trace','13b62a10abdbdb59c2e643241577588be9d7c70a')]:
        d=observations['P196/Foundations/LychrelDigitSums.'+suffix];eq('recorded admitted Foundation '+suffix,d['original']['git_blob'],expected);eq('prior exact reused Foundation '+suffix,pins(d['copy']),pins(d['original']));ck('prior complete Foundation read '+suffix,d['original']['complete_bytes_read'] and d['copy']['complete_bytes_read'])
    eq('exact project closure nodes',closure['project_nodes'],3);eq('exact project closure edges',closure['edges'],[{'from':m,'to':FOUNDATION} for m,_,_ in TARGETS]);eq('source-only native order',closure['new_source_build_order'],[m for m,_,_ in TARGETS]);eq('Foundation Std import only',imports(foundation),['Std'])
    prep=body('context/prepare_leaf_original_flexible_paths.py');ast.parse(prep)
    for token in ["module=packet['module']","packet.get('source_path'","packet.get('audit_path'","meta['endpoints']","x['fully_qualified_name']","old_native=0","assert not f.exists()"]:ck('existing preparer interface '+token,token in prep)
    ck('preparer rejects ambiguous providers','provider ambiguity' in prep);ck('preparer binds exact source/audit',"packet['source']['sha256']" in prep and "packet['audit']['sha256']" in prep)
    ck('standard-axiom checker handles a closed theorem with no axioms',"does not depend on any axioms" in body('context/helper'))
    adapter_packet={'schema':'p196-root179-source-leaf-adapters-v1','status':'SOURCE_ONLY_PENDING_ROOT_NATIVE','origin_index':pins(fs['INDEX.json']),'modules':[m for m,_,_ in TARGETS],'arity_counts':[9,0],'full_endpoints':2,'project_supplier':FOUNDATION,'files':adapter_files,'operations':{'native':0,'provider_originals':0,'refs':0},'qualification':'Metadata/layout only. Individual source/audit blobs were directly fetched; new metadata member identities are computed until separately created and read back. The existing eleven-input corroborating source is not compiled or imported.'}
    adapter_text=json.dumps(adapter_packet,ensure_ascii=False,indent=2)+'\n'
    for f in adapter_files:destination=out/'adapters'/f['path'];destination.parent.mkdir(parents=True,exist_ok=True);destination.write_text(f['content'])
    (out/'ADAPTER_PACKET.json').write_text(adapter_text)
    findings=[
      'The exact unrestricted9 caller is q,L,i,Admissible,interior room,nongrowth and three actual next-column values. No initial-carry, prefix, center, actual196 or future-row assumption is added.',
      'All six input triples retain four low and four reflected carries at the SAME spatial indices; all54 declared local division/emission equations were checked without searching for new assignments.',
      'Seven-output parity forces opposite inner bits; its division equations force the outgoing low carry to equal the incoming reflected carry and coefficient3+10m.',
      'Nine-output parity permits the regular4+10n branch and the exact coefficient9 wrap. Those wrap alternatives occur in both equal initial-bit states and cannot be silently discarded.',
      'Ten-output parity forces equal inner carries; the two division equations then agree. Combining the three cells gives the four regular families and two wrap families retained by the public disjunction.',
      'The six proof-state tuples and their Or injections match the complete public rows, including the nonsequential proof order of the last two arms.',
      'The same six complete coefficient/carry profiles match the independently reviewed eleven-input16e source exactly modulo order. That source supplies corroboration only; it is neither imported nor compiled here.',
      'The eleven-input pointwise G-to-F equality discharges the three nine-input nextColumns premises by transitivity at v,v+1,v+2. Its existing room supplies all three sites; no new actual-history premise is needed.',
      'The private balance helper is byte-literal from the directly fetched6a15 donor. It calls public Foundation folded_carry_transition and next_column_no_overflow with actual symmetry/nongrowth; the donor module itself is not an import.',
      'All successor and reflected indices in the three actual cells are definitionally normalized or explicitly rewritten. i=0 and i+3=L remain allowed by the public domain.',
      'The closed counterexample proves actual finite admissibility, room, nongrowth, the output triple, the input triple, the complete carry vector and exclusion from every proposed four-case row.',
      'The finite row[3,9,15,0,15,9,3] is bounded/symmetric with even center0. Its actual carries are[0,0,0,1,0,1,1,0] and its next coefficients are[7,9,10,2,10,9,7].',
      'The optional fixed decimal realization3990600+60993=4051593 was checked directly. It is an arbitrary finite seed, not an occurrence on the actual196 orbit.',
      'No global realizability of all six necessary profiles, no actual196 occurrence and no global exclusion follows from these two endpoints.',
      'Both full literal imported audits preserve every public hypothesis and result and query the exact endpoint. The closed0 theorem counts as one complete proof endpoint, not zero endpoints.',
      'Source comments distinguish ordinary kernel decide from native_decide. All actual code is free of holes, custom axioms, unsafe/native shortcuts and hidden section-variable premises.',
      'The strict source options and both module namespaces are retained. Source review does not predict compile timing or claim a native axiom result.',
      'Both new modules import only exact accepted Foundation8a865; its definitions/public signatures match the pinned Runtime36 context. Std is supplied by the same accepted toolchain manifest.',
      'Runtime receipt/manifest/control and prior full executable/Foundation observations are bound exactly. No new native process, runtime mutation or accepted old-module rebuild occurs.',
      'The nine complete creation records, two complete header-to-audit transforms and one literal private-helper copy are checked; the false four-case proposal remains explicitly corrected history.',
      'Two independent single-module input adapters preserve every source/audit byte and fit the existing flexible-path preparer. Root must supply actual source owner, admitted provider paths, review and fresh activation.',
      'All17 directly fetched immutable blobs consist of the index, its15 publication members and the private-helper donor. Local corroboration/runtime bodies are explicitly distinguished from fresh Git reads.',
      'Three reviewer-only parser/serializer issues were corrected before the final report: declaration anchoring, multiline array whitespace and an output-path variable collision. Prior checker/log bodies are retained; authoritative sources and audits never changed.',
      'This is a portable DATA/source/API/mathematics review only. Root alone owns exclusive serial native intake, original evidence, object publication and final admission.'
    ]
    report={'schema':'p196-root179-independent-spatial-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS_RUNTIME_COMPATIBILITY_ONLY','reviewer':'direct196_frontier','source_author':'Root179','origin_index':pins(fs['INDEX.json']),'check_count':len(checks),'checks_failed':0,'finding_count':len(findings),'findings':findings,'full_endpoint_count':2,'argument_counts':[9,0],'source_correction_required':False,'full_endpoint_table':endpoints,'complete_reviewed_public_proofs':[sources[i][sources[i].index(' := by',sources[i].index('theorem '+n))+len(' := by'):sources[i].index('\n#print axioms')] for i,(_,n,_) in enumerate(TARGETS)],'sources':[pin(x) for x in sources],'audits':[pin(x) for x in audits],'six_source_rows':rows,'corroboration':{'source':pins(fs['corroboration/Source.lean.txt']),'independent_review':pins(fs['corroboration/REVIEW.json']),'new_compilation':False,'imported':False},'finite_counterexample':{'q':q,'width':L,'index':0,'carry':carry,'digits':digits,'next':nxt,'actual196_occurrence_claim':False,'all_six_realizability_claim':False},'dependency_scope':{'old_project_modules':[FOUNDATION],'copy_only':True,'runtime_control':pins(fs['context/control']),'qualification':data['runtime_binding']['qualification']},'adapter_packet':pin(adapter_text),'inputs':pin(envelope_raw),'decompressed_inputs':pin(raw),'checker':pin(Path(__file__).read_bytes()),'execution':{'native':0,'provider_original_acquisitions':0,'new_assignment_searches':0,'ref_actions':0,'source_edited':False,'audit_edited':False,'author_enumeration_repeated':False,'preparer_executed':False},'reviewer_history':REVIEWER_HISTORY,'checks':checks}
    report_text=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(out/'REVIEW.json').write_text(report_text)
    print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'report':pin(report_text),'adapter_packet':pin(adapter_text)}))

if __name__=='__main__':main()
