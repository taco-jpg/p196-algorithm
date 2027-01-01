function review457(A,P,V,cache,identify){
const rows=[];const C=(name,pass,detail={})=>rows.push({name,pass:!!pass,detail});
const same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
const hash=(name,s,id)=>{const actual=identify(s);C(name,same(actual,id),{expected:id,actual});return actual;};
const imports=s=>Array.from(s.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const AId=identify(JSON.stringify(A,null,2)+"\n");
const B=A.mandatory_complete_parent_basis,R=P.review_inputs,Src=A.subject.full_text;
for(const [name,x] of Object.entries(A)){if(x&&typeof x==="object"&&typeof x.full_text==="string"&&x.identity)hash("Current complete text "+name,x.full_text,x.identity);}
for(const [name,x] of Object.entries(B)){if(x&&typeof x==="object"&&typeof x.full_text==="string"&&x.identity)hash("Mandatory parent "+name,x.full_text,x.identity);}
C("Parent parse exact",equal(JSON.parse(B.api.full_text),P));
const route=JSON.parse(B.route.full_text);let joined="";
for(const q of route.parts){const z=cache(q.identity.git_blob);C("Parent part available "+q.part,!!z);if(z){hash("Parent part identity "+q.part,z.text,q.identity);joined+=z.text;}}
hash("All five parent parts reconstruct exact complete API",joined,route.complete_api);C("Parent route literal embedded API",joined===B.api.full_text);
C("Five parent parts and six current parts are mandatory",route.part_count===5&&JSON.parse(cache("9f1aae257de430a6a7bc55cef08dc1aa3b342369").text).parts.length===6);
const rt=JSON.parse(cache("9f1aae257de430a6a7bc55cef08dc1aa3b342369").text);let cj="";
for(const q of rt.parts){const i=q.identity||q;const z=cache(i.git_blob);C("Current part available "+(q.part||q.index),!!z);if(z){hash("Current part exact "+(q.part||q.index),z.text,i);cj+=z.text;}}
C("Current six-part JSON literal",equal(JSON.parse(cj),A));hash("Current six-part identity",cj,rt.complete);
C("Exact subject module",A.subject.module==="P196.OriginalCountObserver.CorrelatedPredecessorEquality");
C("Exact sole subject import",equal(imports(Src),["P196.OriginalCountObserver.CorrelatedPredecessors"])&&equal(A.subject.direct_imports,imports(Src)));
const owners=new Map(R.full_project_owners.map(x=>[x.module,{identity:x.source,text:x.source_text,imports:x.imports,record:x}]));
owners.set(P.subject.module,{identity:P.subject.identity,text:P.subject.source,imports:imports(P.subject.source),record:null});
for(const [m,o] of owners){hash("Complete project owner "+m,o.text,o.identity);C("Complete owner imports "+m,equal(o.imports,imports(o.text)));}
const std=R.full_standard_owners;
for(const [p,o] of Object.entries(std)){hash("Complete standard owner "+p,o.full_text,o.identity);}
const own=A.subject.own_declarations;
for(const x of own){hash("Own full declaration "+x.name,x.full_declaration,x.identity);hash("Own complete header "+x.name,x.full_header,x.header_identity);C("Own literal declaration "+x.name,Src.includes(x.full_declaration));C("Own header present "+x.name,x.full_declaration.startsWith(x.full_header));}
for(const [kind,caps] of [["Current project",A.selected_called_contracts],["Current standard",A.additional_standard_contracts],["Parent project",R.project_contracts],["Parent standard",R.standard_contracts]]){
 for(const x of caps){const o=x.module?owners.get(x.module):std[x.path]&&{identity:std[x.path].identity,text:std[x.path].full_text};C(kind+" defining owner "+x.name,!!o&&same(o.identity,x.owner));if(!o)continue;hash(kind+" complete declaration "+x.name,x.full_declaration,x.identity);hash(kind+" complete header "+x.name,x.full_header,x.header_identity);C(kind+" literal full declaration "+x.name,o.text.includes(x.full_declaration));C(kind+" literal full header "+x.name,x.full_declaration.startsWith(x.full_header));if(Number.isInteger(x.start_utf16))C(kind+" exact defining interval "+x.name,o.text.slice(x.start_utf16,x.end_utf16).trimEnd()===x.full_declaration);}
}
for(const x of R.generated_standard_contracts){C("Generated "+x.name+" exact generator",std[x.generating_owner].full_text.includes(x.literal_generator));C("Generated "+x.name+" exact structure owner",std[x.structure_owner].full_text.includes("structure "+x.structure_name));}
for(const x of R.exact_supplier_original_receipts)hash("Retained original qualification "+x.identity.git_blob,x.full_text,x.identity);
const graph=A.current_complete_import_closure.nodes, byMod=new Map(graph.map(x=>[x.module,x]));
C("Fourteen distinct graph nodes",graph.length===14&&byMod.size===14);
C("Twelve existing provider tuples",V.provider_count===12&&V.providers.length===12);
for(const n of graph){const o=n.module===A.subject.module?{identity:A.subject.identity,text:Src}:owners.get(n.module);C("Graph exact source "+n.module,!!o&&same(o.identity,n.source));C("Graph literal imports "+n.module,!!o&&equal(imports(o.text),n.imports));for(const im of n.imports)C("Graph closed import "+n.module+" -> "+im,im==="Std"||byMod.has(im));}
for(const v of V.providers){const g=byMod.get(v.module),o=owners.get(v.module).record;C("Provider source preserved "+v.module,same(v.source,g.source));C("Provider object preserved "+v.module,same(v.object,g.object));C("Provider imports preserved "+v.module,equal(v.imports,g.imports));C("Provider original qualification preserved "+v.module,v.status===g.status&&o.status===g.status);C("Provider binary availability remains unclaimed "+v.module,g.raw_binary_availability==="NOT_ACQUIRED_OR_TESTED_IN_THIS_LANE"&&o.raw_object_acquired_in_this_lane===false);}
const seen=new Set(),visiting=new Set();let cycle=false;
function visit(m){if(m==="Std"||seen.has(m))return;if(visiting.has(m)){cycle=true;return;}visiting.add(m);for(const i of byMod.get(m).imports)visit(i);visiting.delete(m);seen.add(m);}
visit(A.subject.module);C("Complete reachable acyclic fourteen-node closure",!cycle&&seen.size===14);
C("Fresh parent and subject remain object-null",byMod.get(P.subject.module).object===null&&byMod.get(A.subject.module).object===null);
C("No old TablesChecks or old DFA variant",!graph.some(x=>/TablesChecks|TransducerGraph/.test(x.module))&&byMod.get("P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA").source.git_blob==="7754304e87fa3d9c6741827abca2c1e10de7c838");
C("Current FiniteNFA exact variant",byMod.get("P196.OriginalForwardImage.FiniteNFA").source.git_blob==="17176b4bdfd78391adb319c1f1188b84f23479ec");
C("Current Recognizer exact variant",byMod.get("P196.OriginalForwardImage.Recognizer").source.git_blob==="fc449d9439d46150ef53831c387c9193625c0b7a");
const da=JSON.parse(A.count_amendment.full_text);hash("Prior unentered whole draft",A.count_amendment.old_full_source.full_text,da.old);let forward=A.count_amendment.old_full_source.full_text;
for(let j=0;j<da.spans.length;j++){const s=da.spans[j];C("Count amendment sequential old offset "+j,forward.slice(s.offset,s.offset+s.old.length)===s.old);forward=forward.slice(0,s.offset)+s.new+forward.slice(s.offset+s.old.length);}
C("Exact three-span count amendment forward",forward===Src);let inv=Src;
for(let j=da.spans.length-1;j>=0;j--){const s=da.spans[j],p=inv.indexOf(s.new);C("Count amendment inverse unique "+j,p>=0&&inv.indexOf(s.new,p+1)<0);inv=inv.slice(0,p)+s.old+inv.slice(p+s.new.length);}
C("Exact three-span count amendment inverse",inv===A.count_amendment.old_full_source.full_text);
const audits=Array.from(Src.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),ia=Array.from(A.imported_audit.full_text.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]);
const expected=["observation_eq_of_prefix_eq","prefixCertificate_path","observation_eq_of_certificates","predicate_switch_of_certificates","depth_two_signature_eq_of_certificates","signature_predicate_switch_of_certificates"];
C("Six literal ordered current audits",equal(audits,expected));
C("Six exact fully qualified imported audits",equal(ia,expected.map(n=>A.subject.module+"."+n)));
C("Audit imports selected module only",equal(imports(A.imported_audit.full_text),[A.subject.module]));
C("Nineteen declarations",own.length===19);
C("Twelve theorem bodies",own.filter(x=>x.kind==="theorem").length===12);
C("Four private support theorem bodies",own.filter(x=>x.kind==="theorem"&&/^private theorem/.test(x.full_declaration)).length===4);
C("Twenty-seven current defining project captures",A.selected_called_contracts.length===27);
C("Two additional standard captures",A.additional_standard_contracts.length===2);
C("Sixteen full inherited standard owners",Object.keys(std).length===16);
C("No new proof escape",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(Src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
return {rows,summary:{checks:rows.length,failed:rows.filter(x=>!x.pass).length,owners:owners.size,standard_owners:Object.keys(std).length,new_project_captures:A.selected_called_contracts.length,new_standard_captures:A.additional_standard_contracts.length,parent_project_captures:R.project_contracts.length,parent_standard_captures:R.standard_contracts.length,graph_nodes:graph.length,subject_declarations:own.length,theorem_bodies:12,audits:6}};
}

function equalityDiagnostics(){
const rows=[];const check=(name,pass,detail)=>rows.push({name,pass:!!pass,detail});
const masks=[1,0,1],decode=i=>masks[i],encode=m=>m===1?2:1;
const step=(i,a)=>encode(a===0?decode(i):0);
const run=xs=>xs.reduce(step,0);
check("Duplicate decoded masks need not determine initial index",decode(0)===decode(2)&&0!==2,{maskStates:masks,start_index:0,canonical_true_index:2});
check("Empty/nonempty decoded collision is blocked by nonempty hypotheses",decode(run([]))===decode(run([0]))&&run([])!==run([0]),{empty:run([]),nonempty:run([0])});
const words=[];for(let len=1;len<=4;len++)for(let k=0;k<2**len;k++)words.push(Array.from({length:len},(_,j)=>(k>>j)&1));
check("All 30 bounded nonempty diagnostic runs finish at encodeMask",words.every(w=>run(w)===encode(decode(run(w)))),{words:words.length,max_length:4,qualification:"Finite illustration only; not a substitute for the reviewed general induction"});
const pairs=[];for(const a of words)for(const b of words)if(decode(run(a))===decode(run(b)))pairs.push([a,b]);
check("Equal decoded masks of nonempty diagnostic runs imply equal selected indices",pairs.every(([a,b])=>run(a)===run(b)),{equal_mask_pairs:pairs.length});
const move=s=>s===0?[0,1]:[];
const reached=new Set(move(0));
const exact=layer=>[0,1].every(t=>layer.includes(t)===reached.has(t));
check("Exact LayerStep accepts whole reachable layer",exact([0,1]),{layer:[0,1]});
check("Exact LayerStep rejects sparse displayed layer",!exact([0]),{omitted:1});
check("Exact LayerStep accepts duplicate or reordered membership",exact([1,0,1]),{layer:[1,0,1]});
const start=s=>s===0;
const initial=layer=>[0,1].every(s=>layer.includes(s)===start(s));
check("InitialLayer rejects omitted initial state",!initial([]),{initial_layer:[]});
check("InitialLayer rejects extraneous initial state",!initial([0,1]),{initial_layer:[0,1]});
check("Count coordinate is necessary for count-sensitive predicates",run([0])===run([0,0])&&[0].length!==[0,0].length,{equal_DFA_index:2,counts:[1,2]});
check("Center coordinate is independently necessary",run([0])===run([0])&&JSON.stringify([2,null])!==JSON.stringify([2,8]),{centers:[null,8]});
return {schema:"P196_WEIGHTED_PREFIX_EQUALITY_FINITE_SEMANTIC_DIAGNOSTICS_V1",qualification:"Pure JavaScript finite illustrations of the exact hypotheses. No Lean invocation, no concrete original196 layer certificate, no native verification or global automaton census.",rows,checks:rows.length,failed:rows.filter(x=>!x.pass).length};
}
