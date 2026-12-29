function reviewDepthSixBulk(S,H){
 const checks=[],findings=[],P=p=>({git_blob:p.git_blob||p.git_blob_sha,bytes:p.bytes,sha256:p.sha256}),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ok=(check,pass)=>checks.push({check,pass:!!pass});
 const A=S.author,I=S.inventory,D=S.derivative,T=S.template,files=A.complete_actual_new_source_files;
 ok("Exact prior D5 generator and closed source-review authority",same(H.textPin(S.priorGenerator),P(D.baseline.pin))&&D.baseline.body===S.priorGenerator&&S.priorReview.independent_checks===6000);
 ok("Exact current generator body and immutable pin",same(H.textPin(S.generator),P(S.index.generator.pin))&&D.current.body===S.generator&&A.generator_body===S.generator);
 ok("Thirty explicit derivative groups",D.groups.length===30);
 let forward=S.priorGenerator;
 const apply=(body,positions,from,to)=>{let out=body;for(let j=positions.length-1;j>=0;j--){const p=positions[j];if(out.slice(p,p+from.length)!==from)throw Error("Literal edit location");out=out.slice(0,p)+to+out.slice(p+from.length);}return out;};
 for(const g of D.groups){
  const positions=[];if(g.from==="")throw Error("Empty forward literal");for(let at=forward.indexOf(g.from);at>=0;at=forward.indexOf(g.from,at+g.from.length))positions.push(at);
  ok("Generator "+g.label+": exact before pin and every occurrence",same(H.textPin(forward),P(g.before_pin))&&same(positions,g.positions));
  forward=apply(forward,g.positions,g.from,g.to);
  ok("Generator "+g.label+": exact after pin",same(H.textPin(forward),P(g.after_pin)));
 }
 ok("Whole current generator forward equality",forward===S.generator);
 let inverse=S.generator;
 for(const g of [...D.groups].reverse()){
  const ps=g.positions.map((p,j)=>p+j*(g.to.length-g.from.length));
  inverse=apply(inverse,ps,g.to,g.from);
  ok("Generator "+g.label+": complete inverse bytes",same(H.textPin(inverse),P(g.before_pin)));
 }
 ok("Whole generator inverse restores reviewed D5 source",inverse===S.priorGenerator);
 ok("Exact accepted D6 next1024 template",same(H.textPin(T),P(S.index.template))&&A.template.body===T);
 ok("New source inventory has684 complete ranges, one451 tail, and one consumer",I.records.length===685&&files.length===686&&I.counts.whole1024===684&&I.counts.tail451===1);
 const tree=S.tree,treeEntries=new Map(tree.tree.map(e=>[e.path,e]));
 ok("Independent physical source tree is exact and complete",tree.sha===S.index.source_tree&&tree.truncated===false&&tree.tree.length===692&&treeEntries.size===692);
 ok("Author tree metadata matches independent physical identity records",same(tree.tree.map(({path,mode,type,sha,size})=>({path,mode,type,sha,...(size===undefined?{}:{size})})),A.source_tree_full_metadata.tree.map(({path,mode,type,sha,size})=>({path,mode,type,sha,...(size===undefined?{}:{size})}))));
 function canonicalTree(path){
  const children=tree.tree.filter(e=>path===""?!e.path.includes("/"):e.path.slice(0,e.path.lastIndexOf("/"))===path);
  children.sort((a,b)=>{const x=a.path.split("/").at(-1)+(a.type==="tree"?"/":""),y=b.path.split("/").at(-1)+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  const chunks=[];let len=0;
  for(const e of children){const name=e.path.split("/").at(-1),sha=e.type==="tree"?canonicalTree(e.path):e.sha;ok("Canonical source-tree child "+e.path,sha===e.sha&&(e.type==="tree"?e.mode==="040000":e.mode==="100644"&&e.type==="blob"));const head=H.utf8((e.type==="tree"?"40000":e.mode)+" "+name+"\0"),raw=Uint8Array.from(sha.match(/../g),x=>parseInt(x,16));chunks.push(head,raw);len+=head.length+raw.length;}
  const bytes=new Uint8Array(len);let at=0;for(const c of chunks){bytes.set(c,at);at+=c.length;}return H.objectHash("tree",bytes);
 }
 ok("Canonical complete source tree recomputes its original Git identity",canonicalTree("")===tree.sha);
 const baseNs="NeutralNineCap.DepthChainProduction.Depth6.Source000064Count001024",baseNumbers=[64,320,576,832],fileMap=new Map(files.map(f=>[f.module,f])),records=[...I.records,I.consumer],rangeBindings=[],declarationBindings=[];
 ok("Every selected module and path is unique",fileMap.size===686&&new Set(files.map(f=>f.relative)).size===686);
 const sourceTreeFiles=tree.tree.filter(e=>e.type==="blob");ok("All and only686 Lean sources are physically selected",sourceTreeFiles.length===686&&sourceTreeFiles.every(e=>e.path.endsWith(".lean")));
 for(const r of records){
  const f=fileMap.get(r.module);if(!f)throw Error("Missing current source");
  const entry=treeEntries.get(r.relative),pin=H.textPin(f.body);
  ok(r.module+": complete source pin and physical tree entry",same(pin,P(r.source))&&same(pin,P(f.pin))&&f.relative===r.relative&&f.actual_ordinary_readback===true&&entry?.sha===pin.git_blob&&entry?.size===pin.bytes);
  const imports=f.body.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
  ok(r.module+": exact original dependency list and source-only status",same(imports,r.imports)&&r.accepted===false&&r.finite_index_credit===0&&r.status==="SOURCE_ONLY_NATIVE_GATE_REQUIRED");
  ok(r.module+": no prohibited source proof mechanisms",!/\b(sorry|admit|axiom|native_decide)\b/.test(f.body)&&!/^#(?:eval|reduce)\b/m.test(f.body));
  const ms=[...f.body.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)\b/gm)],decls=A.complete_own_declarations.filter(d=>d.module===r.module);
  ok(r.module+": complete own declaration census",ms.length===decls.length);
  for(let j=0;j<ms.length;j++){const m=ms[j],end=j+1<ms.length?ms[j+1].index:f.body.indexOf("#print axioms",m.index),region=f.body.slice(m.index,end),d=decls[j],startByte=H.utf8(f.body.slice(0,m.index)).length,endByte=H.utf8(f.body.slice(0,end)).length,header=region.slice(0,region.indexOf(":=")).trim();
   const pass=d.name===m[2]&&d.private===!!m[1]&&d.start_byte===startByte&&d.end_byte===endByte&&d.header===header&&same(H.textPin(region),P(d.complete_region_pin));ok(r.module+"."+m[2]+": full declaration header/body/span",pass);declarationBindings.push({module:r.module,name:m[2],private:!!m[1],start_byte:startByte,end_byte:endByte,header,region_pin:H.textPin(region),pass});
  }
 }
 for(let k=0;k<684;k++){
  const r=I.records[k],f=fileMap.get(r.module),start=1088+1024*k,delta=start-64,ns="NeutralNineCap.DepthChainProduction.Depth6.BulkV1.Source"+String(start).padStart(6,"0")+"Count001024";
  const expected=T.replaceAll(baseNs,ns).replace(/\b(?:64|320|576|832)\b/g,n=>String(Number(n)+delta));
  const numericMap=new Map(baseNumbers.map(n=>[String(n+delta),String(n)]));const restored=f.body.replaceAll(ns,baseNs).replace(/\b\d+\b/g,n=>numericMap.has(n)?numericMap.get(n):n);
  ok(r.module+": whole accepted-template forward and inverse",f.body===expected&&restored===T);
  ok(r.module+": exact contiguous range and universal public type",same(r.range,{start,count:1024,end_exclusive:start+1024})&&r.full_intended_type===ns+".valid (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) : P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck6 hI) "+start+" 1024"&&r.private_decisions===4&&r.typed_joins===3);
  rangeBindings.push({module:r.module,range:r.range,template_inverse:true,private_ranges:[0,256,512,768].map(o=>[start+o,start+o+256]),typed_join_counts:[512,512,1024]});
 }
 const tailR=I.records[684],tail=fileMap.get(tailR.module).body,first=T.indexOf("private theorem checked_0"),second=T.indexOf("private theorem checked_1"),left=T.indexOf("private theorem left_half"),right=T.indexOf("private theorem right_half"),tailNs="NeutralNineCap.DepthChainProduction.Depth6.BulkV1.Source701504Count000451";
 const header=T.slice(0,first).replaceAll(baseNs,tailNs).replace("Four fresh private depth-six","Two fresh private depth-six"),block=T.slice(first,second),half=T.slice(left,right);
 const b0=block.replace(/\b64\b/g,"701504"),b1=block.replace("checked_0","checked_1").replace(/\b64\b/g,"701760").replace(/\b256\b/g,"195");
 const join=half.replace("private theorem left_half","theorem valid").replace(/\b64\b/g,"701504").replace("701504 512 :=","701504 451 :=").replace("701504 256 256","701504 256 195");
 const expectedTail=header+b0+b1+join+"#print axioms valid\nend "+tailNs+"\n";
 ok("Tail whole source is exactly two original private checks and one typed join",tail===expectedTail);
 ok("Tail private256/195 seams and public451 range are exact",701504+256===701760&&701760+195===701955&&256+195===451&&same(tailR.range,{start:701504,count:451,end_exclusive:701955})&&tailR.private_decisions===2&&tailR.typed_joins===1);
 ok("Tail both private proof bodies have exact original inverses",b0.replace(/\b701504\b/g,"64")===block&&b1.replace("checked_1","checked_0").replace(/\b701760\b/g,"64").replace(/\b195\b/g,"256")===block);
 ok("Tail public typed join has the exact accepted left-half inverse",join.replace("theorem valid","private theorem left_half").replace("701504 451 :=","701504 512 :=").replace("701504 256 195","701504 256 256").replace(/\b701504\b/g,"64")===half);
 const all=[...I.calibrations,...I.records],expectedModules=all.map(x=>x.module),expectedEndpoints=all.map(x=>x.endpoints[0]);
 ok("Exact original2 plus685 new inputs partition the full701955 domain",all.length===687&&all.every((r,i)=>i===0?r.range.start===0:all[i-1].range.end_exclusive===r.range.start)&&all.at(-1).range.end_exclusive===701955&&I.records.reduce((n,r)=>n+r.range.count,0)===700867);
 ok("Full input order matches the preserved687-record selection",same(I.full_input_order.map(x=>typeof x==="string"?x:x.module),expectedModules));
 const consumer=fileMap.get(I.consumer.module).body,exprStart=consumer.indexOf("\n  exact ")+9,exprEnd=consumer.indexOf("\ntheorem full_fin",exprStart),expr=consumer.slice(exprStart,exprEnd).trim();
 const tokens=expr.match(/[A-Za-z_][A-Za-z0-9_.]*|\d+|[()]/g)||[];
 ok("Consumer exact-expression tokenization loses no source characters",tokens.join("")===expr.replace(/\s+/g,""));
 let at=0,joins=0;const leaves=[],joinBindings=[],rangeMap=new Map(all.map(r=>[r.endpoints[0],r.range]));
 const take=word=>{const t=tokens[at++];if(word!==undefined&&t!==word)throw Error("Consumer token "+word+" got "+t);return t;};
 function term(){take("(");const name=take();if(name==="ValidRange.join"){take("(");take("sourceCheck6");take("hI");take(")");const start=Number(take()),lc=Number(take()),rc=Number(take());const l=term(),r=term();take(")");const pass=Number.isSafeInteger(start)&&Number.isSafeInteger(lc)&&Number.isSafeInteger(rc)&&l.start===start&&l.count===lc&&r.start===start+lc&&r.count===rc;ok("Full consumer seam "+start+"/"+lc+"/"+rc,pass);joins++;joinBindings.push({start,left_count:lc,right_count:rc,left_end:l.start+l.count,right_start:r.start,end_exclusive:r.start+r.count,pass});return{start,count:lc+rc,depth:1+Math.max(l.depth,r.depth),leaves:l.leaves+r.leaves};}
  take("hI");take(")");const rr=rangeMap.get(name);if(!rr)throw Error("Unbound consumer endpoint "+name);leaves.push(name);return{start:rr.start,count:rr.count,depth:0,leaves:1};
 }
 const full=term();
 ok("Full consumer has686 correct joins,687 ordered inputs, and depth10",at===tokens.length&&joins===686&&full.start===0&&full.count===701955&&full.depth===10&&full.leaves===687&&same(leaves,expectedEndpoints));
 const ns="NeutralNineCap.RangeAssemblies.DepthSixSource";
 const prefix=expectedModules.map(m=>"import "+m).join("\n")+"\n\n/-! Full depth-six source range, pending original native acceptance of every input. -/\nnamespace "+ns+"\n\nopen P196.PackedRankData\nopen NeutralNineCap.EightBulkDepthChainProduction\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 1000\n\ntheorem full_range (hI : D2Inverse) :\n    ValidRange (sourceCheck6 hI) 0 (domain6 hI).count := by\n  change ValidRange (sourceCheck6 hI) 0 701955\n  exact ";
 const suffix="\n\ntheorem full_fin (hI : D2Inverse) :\n    ∀ i : Fin (domain6 hI).count, sourceCheck6 hI i.val=true :=\n  ValidRange.fin (sourceCheck6 hI) (full_range hI)\n\n#print axioms full_range\n#print axioms full_fin\n\nend "+ns+"\n";
 ok("Whole consumer preserves only the original universal contracts and parsed typed expression",consumer===prefix+expr+suffix&&same(I.consumer.imports,expectedModules)&&same(I.consumer.endpoints,[ns+".full_range",ns+".full_fin"]));
 const providerByName=new Map(S.providers.records.map(r=>[r.module,r])),rootByName=new Map(S.root.records.map(r=>[r.module,r]));
 for(const r of I.calibrations){const p=providerByName.get(r.module),q=rootByName.get(r.module);ok(r.module+": original actual Root admission retained",!!p&&!!q&&same(P(p.source),P(r.source))&&same(P(q.source),P(r.source))&&r.accepted===true&&same(p.endpoints,r.endpoints)&&r.acceptance.root_adoption.git_blob===S.index.Root_original_D6_admission.git_blob);}
 const prod="P196.NeutralNineCap.EightBulkDepthChainProduction.Depth6";ok("Production6 is the unchanged actual Root-admitted supplier",same(P(providerByName.get(prod).source),P(I.original_production))&&same(P(rootByName.get(prod).source),P(I.original_production))&&same(H.textPin(S.production),P(I.original_production)));
 for(const s of A.complete_consumed_supplier_modules)ok("Complete consumed supplier source "+s.module,same(H.textPin(s.body),P(s.pin)));
 const packed=A.complete_consumed_supplier_modules.find(x=>x.module==="P196.PackedRankData").body;
 ok("Typed joins and Fin conversion reuse the retained exact supplier",packed.includes("theorem ValidRange.join")&&packed.includes("theorem ValidRange.fin")&&packed.includes("theorem rangeCheck_sound"));
 const ws=s=>s.replace(/\s+/g," ");
 ok("Concrete701955 count is retained by the admitted Data6/Tree6/Production6 chain",/def n : Nat := 701955\b/.test(S.data6)&&ws(S.tree6).includes("abbrev candidateCount : Nat := NeutralNineCap.RankDataRecovered.Depth6.n")&&ws(S.tree6).includes("hcount : D.count=candidateCount")&&ws(S.production).includes("RetainedTreeRecovered.Depth6.keptFor (domain6 hI) (by rfl)"));
 for(const [module,body] of [["P196.NeutralNineCap.RankDataRecovered.Depth6",S.data6],["P196.NeutralNineCap.RetainedTreeRecovered.Depth6",S.tree6]]){const f=S.restore592.files.find(x=>x.module===module&&x.kind==="source");ok("Existing accepted592 source binding "+module,!!f&&same(H.textPin(body),P(f)));}
 ok("Tree6 count-source restoration binds its existing Root admission",S.restore592.tree6_root_admission.git_blob===S.tree6RootPin.git_blob||S.restore592.tree6_root_admission.git_blob_sha===S.tree6RootPin.git_blob);
 ok("Total source bytes and complete4793 declarations agree",files.reduce((n,f)=>n+H.textPin(f.body).bytes,0)===1946120&&declarationBindings.length===4793&&A.complete_own_declarations.length===4793);
 ok("No new native acceptance or finite credit is inferred",S.index.new_native_invocations===0&&S.index.new_acceptance===0&&S.index.new_finite_index_credit===0&&I.new_native_invocations===0&&I.new_native_acceptance===0&&I.new_finite_index_credit===0);
 findings.push("The684 full1024 files preserve the entire admitted four-private256 template under only the exact namespace and numerical offset map.");
 findings.push("The451 tail uses private checks at701504/count256 and701760/count195, joined at the exact shared boundary701760.");
 findings.push("The parsed full consumer uses all687 original/new valid hI endpoints exactly once; every one of686 join seams matches and the full proof tree has depth10.");
 findings.push("The full consumer's concrete701955 count is bound through accepted Data6.n, Tree6.candidateCount, and the already-compiled Production6 by-rfl count adapter.");
 return{schema:"p196.frontier190.d6-bulk-source-independent-result.v1",status:checks.every(x=>x.pass)?"CLOSED_BOUNDED_SOURCE_DERIVATIVE_NO_NATIVE_CREDIT":"CORRECTION_REQUIRED",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),findings,range_bindings:rangeBindings,tail:{range:tailR.range,private_ranges:[[701504,701760],[701760,701955]],typed_join:{start:701504,left:256,right:195}},consumer:{inputs:687,joins,depth:full.depth,range:[0,701955],join_bindings:joinBindings,ordered_endpoints:leaves},complete_own_declaration_bindings:declarationBindings,source_files:686,source_bytes:1946120,own_declarations:4793,new_candidate_indices:700867,new_native_credit:0,author_generator_invocations:0,predicate_evaluations:0,accepted_proof_repetition:0,Lean_invocations:0};
}
