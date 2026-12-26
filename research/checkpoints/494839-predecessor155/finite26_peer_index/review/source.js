function reviewForestExtensionSources(index,files,data,oldApi,midApi,oldData,midData,forestApi,H,D){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=t=>t.replace(/\s+/g," ").trim(),R=r=>"["+r.join(",")+"]";
 const ns="W20ScalarT240.Terminal22TenOneFiveEighteenColumn",stem="P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumn",O="Terminal22TenOneEightEighteenNextColumn",M="Terminal22PersistentColumnFiveCut",base="P196.W20ScalarT240.";
 const records=[],byName=new Map(),prints=[],fileRecords=[],trees=[],partitions=[],bindings=[];
 const filesMap=new Map(files.map(x=>[x.record.module,x]));
 function readTree(body,label){
  const toks=body.match(/\.empty|\.node|\(|\)|\[[0-9,]*\]/g)||[];ck("tree grammar "+label,toks.join("")===body.replace(/\s+/g,""));let at=0;
  function go(){if(toks[at]===".empty"){at++;return {rows:[],height:0};}ck("tree open "+label+"/"+at,toks[at++]==="("&&toks[at++]===".node");const a=go(),token=toks[at++];ck("tree row token "+label+"/"+at,typeof token==="string"&&/^\[[0-9,]*\]$/.test(token));const row=JSON.parse(token),b=go();ck("tree close "+label+"/"+at,toks[at++]===")");return {rows:[...a.rows,row,...b.rows],height:1+Math.max(a.height,b.height)};}
  const value=go();ck("tree all tokens consumed "+label,at===toks.length);return value;
 }
 for(const f of index.files){
  const o=filesMap.get(f.module);ck("full source pin "+f.module,!!o&&eq(H.pin(o.text),{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256}));
  const ds=D(o.text),imports=[...o.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),ps=[...o.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  ck("source namespace "+f.module,o.text.includes("namespace "+ns+"\n")&&o.text.trimEnd().endsWith("end "+ns));
  ck("source exact openings "+f.module,o.text.includes("open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\n"));
  ck("source exact options "+f.module,o.text.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n"));
  let rest=o.text;
  for(const d of ds){ck("globally unique declaration "+d.name,!byName.has(d.name));byName.set(d.name,{...d,module:f.module,source:o.pin});records.push({module:f.module,source:o.pin,qualifiedName:ns+"."+d.name,declaration:d});rest=rest.replace(d.full,"");}
  rest=rest.replace(/^import .+$/gm,"").replace(/^namespace .+$/gm,"").replace(/^open .+$/gm,"").replace(/^set_option .+$/gm,"").replace(/^#print axioms .+$/gm,"").replace(/^end .+$/gm,"").trim();
  ck("complete source command coverage "+f.module,rest==="");ck("file print count "+f.module,ps.length===f.prints);prints.push(...ps.map(x=>ns+"."+x));
  fileRecords.push({module:f.module,path:f.path,source:o.pin,imports,prints:ps,declaration_names:ds.map(x=>x.name),complete_declarations:ds});
 }
 const get=n=>{const x=byName.get(n);ck("declaration present "+n,!!x);return x;};
 const same=(n,type,body)=>{const d=get(n);ck("complete type "+n,norm(d.type)===norm(type));ck("complete body "+n,norm(d.body)===norm(body));return d;};
 const oldBy=new Map(oldApi.records.map(x=>[x.declaration.name,x])),midBy=new Map(midApi.records.map(x=>[x.declaration.name,x]));
 const sorted=(rows)=>rows.slice().sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;});
 const ordered=new Map(),phaseParts=new Map();let partitionCount=0;
 for(const l of data.levels){
  const s=l.phase,expected=sorted(l.nodes.map(x=>x.row)),tree=get("rTree"+s),parsed=readTree(tree.body,"rTree"+s);
  ck("tree exact type "+s,tree.type==="def rTree"+s+" : PrefixTree");ck("tree all saved members "+s,eq(parsed.rows,expected));ck("tree unique rows "+s,new Set(parsed.rows.map(JSON.stringify)).size===parsed.rows.length);
  ordered.set(s,expected);same("rAt"+s,"def rAt"+s+" : List (List Nat)","members rTree"+s);
  same("fTree"+s,"def fTree"+s+" : Forest",".join (.join (.leaf "+O+".pTree"+s+") (.leaf "+M+".nTree"+s+")) (.leaf rTree"+s+")");
  same("fAt"+s,"def fAt"+s+" : List (List Nat)","forestMembers fTree"+s);
  for(const [prior,priorData,prefix,kind] of [[oldBy,oldData,"p","old"],[midBy,midData,"n","middle"]]){
   const tr=prior.get(prefix+"Tree"+s),ar=prior.get(prefix+"At"+s);ck("complete prior API definitions "+kind+"/"+s,!!tr&&!!ar&&tr.declaration.type==="def "+prefix+"Tree"+s+" : PrefixTree"&&ar.declaration.body==="members "+prefix+"Tree"+s);
   const pr=readTree(tr.declaration.body,kind+"Tree"+s),expectedPrior=sorted(priorData.levels.find(x=>x.phase===s).nodes.map(x=>x.row));
   ck("entire reused tree saved members "+kind+"/"+s,eq(pr.rows,expectedPrior));bindings.push(tr,ar);
  }
  trees.push({phase:s,rows:parsed.rows,height:parsed.height,full_tree:tree.full,full_tree_pin:tree.full_pin,forest_definition:get("fTree"+s).full});
  if(s===45)continue;
  const rowsNames=[],proofNames=[],combined=[];
  for(let i=0;i<Math.ceil(expected.length/32);i++){
   const suffix=String(i).padStart(3,"0"),rn="rows"+s+"_"+suffix,pn="part"+s+"_"+suffix,rows=JSON.parse(get(rn).body),want=expected.slice(32*i,32*(i+1));
   ck("literal partition "+rn,eq(rows,want)&&rows.length>0&&rows.length<=32);same(rn,"def "+rn+" : List (List Nat)",JSON.stringify(want));
   same(pn,"theorem "+pn+" : forestStepClaim "+s+" "+rn+" fTree"+(s+1)+" ("+O+".extendedGuard "+(s+1)+")","by\n  unfold forestStepClaim\n  decide +kernel");
   rowsNames.push(rn);proofNames.push(pn);combined.push(...rows);partitionCount++;
   partitions.push({phase:s,index:i,rows,rows_declaration:get(rn),proof_declaration:get(pn)});
  }
  ck("partition whole ordered union "+s,eq(combined,parsed.rows));phaseParts.set(s,{rowsNames,proofNames});
 }
 for(let s=22;s<=44;s++){
  const n=s+1,{rowsNames,proofNames}=phaseParts.get(s),guard="("+O+".extendedGuard "+n+")";
  same("partition"+s,"theorem partition"+s+" : rAt"+s+"="+rowsNames.join(" ++ "),"by\n  decide +kernel");
  const rhs=proofNames.length===1?"  exact "+proofNames[0]+" c":"  simp only [List.all_append, Bool.and_eq_true]\n  exact ⟨"+proofNames.map(p=>p+" c").join(",")+"⟩";
  same("newStep"+s,"theorem newStep"+s+" : forestStepClaim "+s+" rAt"+s+" fTree"+n+" "+guard,"by\n  intro c\n  rewrite [partition"+s+"]\n"+rhs);
  const old=".leaf "+O+".pTree"+n,mid=".leaf "+M+".nTree"+n,extra=".leaf rTree"+n;
  const proof="by\n  have hOld : forestStepClaim "+s+" "+O+".pAt"+s+" fTree"+n+" "+guard+" :=\n    extend_right "+s+" "+O+".pAt"+s+" (.join ("+old+") ("+mid+")) ("+extra+") "+guard+"\n      (extend_right "+s+" "+O+".pAt"+s+" ("+old+") ("+mid+") "+guard+"\n        (from_tree_step "+s+" "+O+".pAt"+s+" "+O+".pTree"+n+" "+guard+" "+O+".step"+s+"))\n  have hMid : forestStepClaim "+s+" "+M+".nAt"+s+" fTree"+n+" "+guard+" :=\n    extend_right "+s+" "+M+".nAt"+s+" (.join ("+old+") ("+mid+")) ("+extra+") "+guard+"\n      (from_pair_step "+s+" "+M+".nAt"+s+" "+O+".pTree"+n+" "+M+".nTree"+n+" "+guard+" "+M+".newStep"+s+")\n  exact append_sources "+s+" ("+O+".pAt"+s+" ++ "+M+".nAt"+s+") rAt"+s+" fTree"+n+" "+guard+"\n    (append_sources "+s+" "+O+".pAt"+s+" "+M+".nAt"+s+" fTree"+n+" "+guard+" hOld hMid) newStep"+s;
  same("step"+s,"theorem step"+s+" : forestStepClaim "+s+" fAt"+s+" fTree"+n+" "+guard,proof);
  const a=oldBy.get("step"+s),b=midBy.get("newStep"+s);
  ck("reused old theorem exact type "+s,!!a&&norm(a.declaration.type)===norm("theorem step"+s+" : treeStepClaim "+s+" pAt"+s+" pTree"+n+" (extendedGuard "+n+")"));
  ck("reused middle theorem exact type "+s,!!b&&norm(b.declaration.type)===norm("theorem newStep"+s+" : pairTreeStepClaim "+s+" nAt"+s+" "+O+".pTree"+n+" nTree"+n+" "+guard));bindings.push(a,b);
 }
 same("empty45","theorem empty45 : fAt45=[]","by\n  change ("+O+".pAt45 ++ "+M+".nAt45) ++ rAt45 = []\n  simp only ["+O+".empty45, "+M+".empty45, List.nil_append, rAt45, rTree45, members]");
 same("seed","def seed : List Nat",R(data.seed));
 same("seed_extension_mem","theorem seed_extension_mem : ∀ q : Fin 18, seed ++ [q.val] ∈ rAt22","by\n  decide +kernel");
 same("seed_extension_forest_mem","theorem seed_extension_forest_mem (q : Fin 18) : seed ++ [q.val] ∈ fAt22","by\n  exact List.mem_append.mpr (Or.inr (seed_extension_mem q))");
 for(const [api,prefix] of [[oldBy,"p"],[midBy,"n"]]){const e=api.get("empty45");ck("prior empty theorem "+prefix,!!e&&norm(e.declaration.type)===norm("theorem empty45 : "+prefix+"At45=[]"));bindings.push(e);}
 const treeImports=[base+"PrefixTreeForest",base+O+"Guards",...data.levels.flatMap(l=>[base+O+"Tree"+l.phase,base+M+"Tree"+l.phase])];
 const finiteImports=[base+O+"Finite",base+M+"Finite",stem+"Seeds",...Array.from({length:23},(_,i)=>stem+"Parts"+(22+i))];
 for(const f of fileRecords){
  const suffix=f.module.slice(stem.length);const want=suffix==="Trees"?treeImports:suffix==="Finite"?finiteImports:[stem+"Trees"];ck("complete direct imports "+f.module,eq(f.imports,want));
  const names=suffix==="Trees"?[]:suffix==="Seeds"?["seed_extension_mem","seed_extension_forest_mem"]:suffix==="Finite"?[...Array.from({length:23},(_,i)=>["partition"+(22+i),"newStep"+(22+i),"step"+(22+i)]).flat(),"empty45"]:phaseParts.get(Number(suffix.slice(5))).proofNames;
  ck("complete print identities "+f.module,eq(f.prints,names));
 }
 ck("all source modules",files.length===26&&fileRecords.length===26);
 ck("all declarations",records.length===273);ck("all fifty-two parts",partitionCount===52);
 ck("all124 prints",prints.length===124&&new Set(prints).size===124);
 ck("all old and middle API pins",bindings.every(x=>eq(H.pin(x.declaration.full),x.declaration.full_pin)));
 ck("six forest theorem endpoints available",["from_tree_step","from_pair_step","extend_right","append_sources","caps_forest_forward_mem","forest_contains_mem"].every(n=>forestApi.declarations.some(d=>d.name===n)));
 const publicRecords=records.filter(x=>!/^(rows|part\d|partition)/.test(x.declaration.name));
 const buildOrder=[stem+"Trees",stem+"Seeds",...Array.from({length:23},(_,i)=>stem+"Parts"+(22+i)),stem+"Finite"];
 return {schema:"p196-forest-extension26-independent-source-comparison-v1",checks,failed:0,fileRecords,trees,partitions,complete_called_prior_API:bindings,complete_forest_API:forestApi.declarations,publicRecords,buildOrder,counts:{sources:26,bytes:files.reduce((n,f)=>n+f.pin.bytes,0),declarations:records.length,trees:trees.length,partitions:partitionCount,steps:23,prints:prints.length,public_declarations:publicRecords.length},qualification:"All complete declaration bodies and source commands were checked structurally. The author generator, Lean kernel and transition model were not invoked."};
}