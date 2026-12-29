function rootFinitePeer(input,H) {
const {original:o,inventory:inv,api,sourceMap:map,core}=input;
const checks=[],reviewed=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const C=(name,pass)=>checks.push({name,pass:Boolean(pass)});
const slim=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const norm=s=>s.replace(/\s+/g," ").trim(), list=xs=>"["+xs.join(",")+"]";
const row=r=>"("+list(r[0])+","+r[1]+","+r[2]+")",rows=rs=>"["+rs.map(row).join(",")+"]";
const edges=es=>"["+es.map(e=>"("+e.join(",")+")").join(",")+"]",args=a=>a[0]+" "+list(a[1])+" "+a.slice(2).join(" ");
const root="P196.UniformCapLeftTailDynamics.";
const sources=new Map(Object.entries(map.files).map(([p,t])=>[p.replace(/\.lean$/,"").replaceAll("/","."),t]));
const providers=new Map(api.complete_project_sources.map(p=>[p.module,p])),accepted=new Map(core.pairs.map(p=>[p.module,p]));
function declarations(s) {
 const starts=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)],out=new Map();
 for(let i=0;i<starts.length;i++) {
  const m=starts[i],next=starts[i+1]?.index??s.length,tail=s.slice(m.index,next),stop=tail.search(/^#print axioms|^end /m);
  if(out.has(m[1]))throw Error("Duplicate declaration "+m[1]);
  out.set(m[1],{offset:m.index,text:tail.slice(0,stop<0?tail.length:stop).trimEnd()});
 } return out;
}
const decls=new Map([...sources].map(([m,s])=>[m,declarations(s)]));
C("four source subjects",sources.size===4&&inv.subjects.length===4);
for(const sub of inv.subjects) {
 const s=sources.get(sub.module),ds=decls.get(sub.module);
 C("full source identity "+sub.module,eq(H.id(s),slim(sub.identity)));
 C("direct imports "+sub.module,eq([...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),sub.imports));
 C("fixed source options "+sub.module,["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)));
 C("no prohibited commands "+sub.module,!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|^#eval\b|skipKernelTC/m.test(s));
 C("complete theorem inventory "+sub.module,eq([...ds].filter(([,d])=>/^theorem /.test(d.text)).map(([n])=>n),sub.bodies.map(b=>b.name)));
 C("complete ordered audits "+sub.module,eq([...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),sub.bodies.map(b=>b.audit)));
 for(const b of sub.bodies) {
  const d=ds.get(b.name);
  C("literal complete body "+sub.namespace+"."+b.name,d?.offset===b.offset&&eq(H.id(d.text),slim(b.identity))&&norm(d.text.split(" := by")[0])===norm(b.header));
 }
}
for(const p of api.complete_project_sources) {
 const a=accepted.get(p.module);
 C("complete accepted provider "+p.module,eq(H.id(p.full_text),slim(p.identity))&&!!a&&a.source_sha256===p.identity.sha256&&a.source_sha256===p.accepted_pair.source_sha256&&a.object_sha256===p.accepted_pair.object_sha256&&eq(a.imports,p.accepted_pair.imports));
}
for(const c of api.project_contracts) {
 const p=providers.get(c.module);
 C("whole project contract "+c.module+"."+c.name,!!p&&eq(slim(p.identity),slim(c.source_identity))&&p.full_text.slice(c.offset,c.offset+c.text.length)===c.text&&eq(H.id(c.text),slim(c.declaration_identity)));
}
for(const [path,p]of Object.entries(api.complete_standard_sources)) C("pinned complete standard owner "+path,eq(H.id(p.full_text),slim(p.identity))&&p.repository==="leanprover/lean4"&&p.ref==="6caaee842e9495688c1567e78c0e68dbb96942aa");
for(const c of api.standard_contracts) {
 const p=Object.values(api.complete_standard_sources).find(p=>p.path===c.owner.path);
 C("whole standard capture "+c.name,!!p&&eq(slim(p.identity),slim(c.owner.identity))&&p.full_text.slice(c.offset,c.offset+c.text.length)===c.text&&eq(H.id(c.text),slim(c.identity)));
}
const available=new Map([...providers].map(([m,p])=>[m,p.accepted_pair.imports]));
for(const sub of inv.subjects)available.set(sub.module,sub.imports);
function reachable(m,goal,seen=new Set()) {
 if(m===goal)return true;if(seen.has(m))return false;seen.add(m);
 return(available.get(m)||[]).some(d=>reachable(d,goal,seen));
}
const byCell=new Map(),cellsModule=root+"RootEightPhaseElevenQuery1768Cells",cellDecls=decls.get(cellsModule);
inv.cell_plan.fresh.forEach((c,j)=>{
 const name="cell_"+String(j).padStart(3,"0"),decl=cellDecls.get(name);
 C("fresh cell key "+name,c.key===JSON.stringify(c.args));
 C("complete fresh cell statement/body "+name,norm(decl.text)===norm("theorem "+name+" : prefixPortTransitions "+args(c.args)+"="+edges(c.edges)+" := by decide"));
 byCell.set(c.key,{name:"UniformCapLeftTailDynamics.Q11Query1768Cells."+name,module:cellsModule,args:c.args,edges:c.edges});
 reviewed.push({kind:"new_cell",name,complete_text:decl.text,identity:H.id(decl.text),original_uses:c.uses});
});
for(const c of api.reused_accepted_cell_contracts) {
 const p=providers.get(c.provider.module),d=c.complete_declaration,local=c.provider.name.split(".").at(-1);
 C("accepted cell exact whole capture "+c.provider.name,!!p&&eq(slim(p.identity),slim(c.provider.source_identity))&&p.full_text.slice(d.offset,d.offset+d.text.length)===d.text&&eq(H.id(d.text),slim(d.identity)));
 C("accepted cell original arguments "+c.provider.name,c.key===JSON.stringify(c.args)&&eq(c.args,c.provider.args)&&eq(c.edges,c.provider.edges)&&norm(d.text.split(" := by")[0])===norm("theorem "+local+" : prefixPortTransitions "+args(c.args)+"="+edges(c.edges)));
 C("cell key unique "+c.key,!byCell.has(c.key));
 byCell.set(c.key,{name:c.provider.name,module:c.provider.module,args:c.args,edges:c.edges});
}
C("exact distinct new/reused cell counts",inv.cell_plan.fresh.length===55&&api.reused_accepted_cell_contracts.length===76&&byCell.size===131);
let nodes=0,edgeCount=0;
for(const kind of ["q11","q9"]) {
 const q=o[kind],module=root+(kind==="q11"?"RootEightPhaseElevenQuery1768Coverage":"RootEightPhaseNineQuery1009EmptyCoverage"),ds=decls.get(module);
 const p=kind==="q11"?2:6,target=q.query.C??q.query.D,idx=new Map(q.nodes.map(n=>[n.id,n.node]));
 C(kind+" complete original node counts",idx.size===q.node_count);
 C(kind+" original raw count",q.decoded.root_rows.length===(kind==="q11"?32:0)&&q.query.raw_count===q.decoded.root_rows.length);
 const ordered=q.nodes.slice().sort((a,b)=>a.node[0].length-b.node[0].length||a.id-b.id),seen=new Set();
 for(const {id,node:n}of ordered) {
  nodes++;edgeCount+=n[7].length;
  const name="saved_node_"+id,outName="saved_rows_"+id,d=ds.get(name),out=q.decoded.node_rows[id],tail=list(n[0].slice(1)),seed=list(n[1]),state=list(n[0])+" "+seed+" "+n.slice(2,7).join(" ");
  C(kind+" node output literal "+id,ds.get(outName)?.text==="def "+outName+" : List EndpointRow := "+rows(out));
  C(kind+" original node inventory "+id,inv.complete_nodes.some(v=>v.kind===kind&&v.id===id&&eq(v.packed_node,n)&&eq(v.ordered_output,out)&&v.original_query===q.query.index&&v.epoch===q.query.epoch));
  let expected="theorem "+name+" : PlainNodeCoverage "+state+" "+outName+" := by ";
  if(n[0].length===0)expected+="exact plain_node_nil "+seed+" "+n.slice(2,7).join(" ")+" "+outName+" (by decide)";
  else {
   const es=n[7].map(e=>e.slice(0,3)),el=edges(es),key=JSON.stringify([n[0][0],n[1],...n.slice(2,7)]),cell=byCell.get(key);
   C(kind+" exact saved edge equation "+id,!!cell&&eq(cell.edges,es));
   C(kind+" imported edge owner "+id,!!cell&&reachable(module,cell.module));
   expected+="have hChildren : ∀ e, e∈"+el+" → PrefixTransitionCover "+tail+" "+seed+" "+n[2]+" "+n[3]+" (fun result => result∈"+outName+") e := by intro e hEdge ";
   if(!es.length)expected+="exact False.elim (List.not_mem_nil hEdge) ";
   else {
    expected+="simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge rcases hEdge with "+es.map(()=>"rfl").join(" | ")+" ";
    for(const e of n[7]) {
     C(kind+" original child prior and present "+id+"→"+e[4],idx.has(e[4])&&seen.has(e[4]));
     if(es.length>1)expected+="· ";
     expected+="intro child hChild have hMember : child∈saved_rows_"+e[4]+" := saved_node_"+e[4]+" child hChild "+
      "have hLift : ((saved_rows_"+e[4]+").map (prependEndpoint "+e[0]+")).all (fun result => decide (result∈"+outName+"))=true := by decide +kernel "+
      "exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint "+e[0]+" child) (List.mem_map.mpr ⟨child,hMember,rfl⟩)) ";
    }
   }
   expected+="intro result hResult exact prefix_cons_cover_of_edges "+n[0][0]+" "+tail+" "+seed+" "+n.slice(2,7).join(" ")+" "+el+" (fun result => result∈"+outName+") "+cell?.name+" hChildren result hResult";
  }
  C(kind+" complete node proof normal form "+id,!!d&&norm(d.text)===norm(expected));
  reviewed.push({kind:"node",query:q.query.index,epoch:q.query.epoch,id,original_node:n,output:out,complete_definition:ds.get(outName)?.text,complete_text:d?.text,identity:d?H.id(d.text):null});
  seen.add(id);
 }
 C(kind+" target definition",ds.get("savedTarget").text==="def savedTarget : List Nat := "+list(target));
 C(kind+" all ordered raw alternatives",ds.get("savedRawRows").text==="def savedRawRows : List EndpointRow := "+rows(q.decoded.root_rows));
 C(kind+" full zero root state",eq(idx.get(q.query.roots[0]).slice(0,7),[target,[],1,0,1,0,p]));
 C(kind+" full one root state",eq(idx.get(q.query.roots[1]).slice(0,7),[target,[],1,0,1,1,p+1]));
 C(kind+" second original root empty",q.decoded.node_rows[q.query.roots[1]].length===0);
 const rawExpected="theorem saved_raw_coverage : ∀ result, result∈invWithPorts savedTarget [] 1 1 "+p+" → result∈savedRawRows := by exact inv_with_ports_cover savedTarget [] 1 1 "+p+" (fun result => result∈savedRawRows) (by intro result hResult exact saved_node_"+q.query.roots[0]+" result hResult) (by intro result hResult have hEmpty : result∈([] : List EndpointRow) := saved_node_"+q.query.roots[1]+" result hResult exact False.elim (List.not_mem_nil hEmpty))";
 C(kind+" complete both-root coverage",norm(ds.get("saved_raw_coverage").text)===norm(rawExpected));
 if(kind==="q11") {
  const retained=q.original_refilter_record.retained.map(r=>[r[1],r[2],r[3]]);
  C("all three original retained annotations",retained.length===3&&ds.get("savedOutputs").text==="def savedOutputs : List EndpointRow := "+rows(retained));
  C("closed thirty-two-row exact terminal filter",norm(ds.get("saved_terminal_filter").text)===norm("theorem saved_terminal_filter : savedRawRows.filter (fun result => terminal16ExactPrefixPossible result.1 6 result.2.1)=savedOutputs := by decide +kernel"));
  C("complete filtered membership proof",norm(ds.get("saved_query1768_coverage").text)===norm("theorem saved_query1768_coverage : FilteredEndpointCoverage savedTarget [] 1 1 2 6 savedOutputs := by intro result hResult hTerminal have hFiltered : result∈savedRawRows.filter (fun entry => terminal16ExactPrefixPossible entry.1 6 entry.2.1) := List.mem_filter.mpr ⟨saved_raw_coverage result hResult,hTerminal⟩ rw [saved_terminal_filter] at hFiltered exact hFiltered"));
 } else {
  C("raw empty cover without terminal premise",norm(ds.get("saved_query1009_impossible").text)===norm("theorem saved_query1009_impossible (result : EndpointRow) (hResult : result∈invWithPorts savedTarget [] 1 1 6) : False := by exact List.not_mem_nil (saved_raw_coverage result hResult)"));
  C("filtered empty corollary",norm(ds.get("saved_query1009_coverage").text)===norm("theorem saved_query1009_coverage : FilteredEndpointCoverage savedTarget [] 1 1 6 8 [] := by intro result hResult _ exact False.elim (saved_query1009_impossible result hResult)"));
 }
 for(const [name,d]of ds)if(/^theorem /.test(d.text)&&!name.startsWith("saved_node_"))reviewed.push({kind:"root_cover",module,name,complete_text:d.text,identity:H.id(d.text)});
}
C("all135 nodes and154 edges",nodes===135&&edgeCount===154);
C("all196 finite bodies reviewed",reviewed.length===196);
C("actual unchanged current source",H.id(sources.get(root+"RootEightPhaseThirteenQuery1768SourceEndpoint")).git_blob==="7278fb26d7f45d6c9e12618bfd27d1e2b6f918ee");
C("cohort201 bodies/audits",inv.subjects.reduce((s,x)=>s+x.bodies.length,0)===201);
return {schema:"p196-root-query1768-finite-full-source-peer/v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"REVIEW_FAILED",
 totals:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,finite_bodies:196,node_bodies:nodes,edges:edgeCount,new_cell_bodies:55,reused_cell_contracts:76,actual_bodies_separate_peer:5},
 checks,complete_reviewed_finite_bodies:reviewed,
 actions:{author_generator_calls:0,inverse_calls:0,terminal_predicate_calls:0,transition_calls:0,compiler_calls:0,kernel_calls:0,accepted_proof_replays:0},
 qualification:"Full source/hash/API/ordered-original-record review; proof normal forms are compared after whitespace normalization while every complete source/body retains exact byte identity. Native proof execution remains pending. The five actual-parent consumer bodies have a separate Tail review."};
}