"use strict";
function verifySource35SelectedEzeroSixth(I){
 const U=Function(I.byte_utility.raw+"\nreturn P196RawDataBytes;")(),checks=[],cache=new Map();
 const id=s=>{if(!cache.has(s))cache.set(s,U.rawIdentity(U.utf8Encode(s)));return cache.get(s);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const match=(s,p)=>{const x=id(s);return x.computed_git_blob===p.git_blob&&(p.bytes===undefined||x.bytes===p.bytes)&&(p.sha256===undefined||x.sha256===p.sha256);};
 check("author input",I.schema==="p196-source35-selected-ezero-sixth-author-input-v1"&&I.author==="/root/current_gaps");
 check("fixed byte utility",id(I.byte_utility.raw).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
 check("fixed source parser",id(I.parser.raw).computed_git_blob==="0daae3184d2dd54242b3e6543422bcaab0e2d98e");
 const P=Function(I.parser.raw+";return {declaration,parseExpression,flattenRight,normalized,maskComments};")();
 const F=I.files,s=F.source.content,name="source35_selected_nongrowing_donor_sixth_correlation",ns="P196.Actual196NongrowthAdjacency.ZeroGapSource35SelectedEzeroSixthCorrelation";
 const d=P.declaration(s,name),parent=P.declaration(I.parent.source.content,"source35_selected_nongrowing_donor_fifth_parameter_zero"),api=JSON.parse(F.api.content),types=JSON.parse(F.types.content),graph=JSON.parse(F.closure.content),contract=JSON.parse(F.contract.content);
 check("seven complete artifacts",Object.keys(F).length===7);
 for(const [key,r]of Object.entries(F))check("exact artifact "+key,match(r.content,r));
 check("selected source bb048",F.source.git_blob==="bb048f273f56f07d35411ad70b841245c6740140");
 check("selected full13 audit",F.audit.git_blob==="dbc5dde19b4565cc4059cbff8a8f889a5e3cb81c");
 for(const key of ["source","audit","full_type"])check("exact parent "+key,match(I.parent[key].content,I.parent[key]));
 check("parent e90 source exact",I.parent.source.git_blob==="e90d84c99842b5ef2a448620388a66fe9092a1ad");
 check("parent independent203 exact",match(I.parent.independent_index_raw,I.parent.independent_index_pin)&&I.parent.independent_index_pin.git_blob==="809bbd08296361b50e5c3cce7566ea9a1020c56e");
 const inv=I.complete_inverse;
 check("full inverse identity",match(JSON.stringify(inv,null,2)+"\n",I.complete_inverse_identity));
 let stages=0,positions=0;
 function pair(p){
  let a=p.before;
  for(const t of p.stages){check("forward literal "+p.label+"/"+stages,a.slice(t.at,t.at+t.before.length)===t.before);a=a.slice(0,t.at)+t.after+a.slice(t.at+t.before.length);stages++;positions+=t.occurrences;}
  check("whole forward "+p.label,a===p.after);
  let b=p.after;
  for(const t of [...p.stages].reverse()){check("inverse literal "+p.label+"/"+t.at,b.slice(t.at,t.at+t.after.length)===t.after);b=b.slice(0,t.at)+t.before+b.slice(t.at+t.after.length);}
  check("whole inverse "+p.label,b===p.before);
 }
 check("seven whole new-file pairs",inv.files.length===7&&inv.files.every(p=>p.before===""));
 for(const p of inv.files){pair({...p,label:p.path});check("pair matches selected "+p.role,p.after===F[p.role].content&&id(p.after).computed_git_blob===p.after_git_blob&&id(p.before).computed_git_blob===p.before_git_blob);}
 for(const p of inv.header_correspondences)pair(p);
 pair(inv.prepublication_normalization);
 check("eleven exact stages and positions",stages===11&&positions===11&&inv.counts.stages===11&&inv.counts.positions===11);
 check("normalization public type unchanged",P.declaration(inv.prepublication_normalization.before,name).header===d.header&&inv.prepublication_normalization.after===s);
 check("only one preventive insertion",inv.prepublication_normalization.stages.length===1&&inv.prepublication_normalization.stages[0].before===""&&!inv.prepublication_normalization.observed_native_failure);
 check("all nine literal index changes",count(inv.prepublication_normalization.stages[0].after,"change ")===9&&s.includes(inv.prepublication_normalization.stages[0].after));
 check("canonical width block literal",I.parent.source.content.includes(inv.literal_correspondence.body)&&s.includes(inv.literal_correspondence.body));
 check("one public endpoint",same([...P.maskComments(s).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[name]));
 check("exact full13 caller",d.prefix.replace("theorem "+name,"theorem source35_selected_nongrowing_donor_fifth_parameter_zero")===parent.prefix&&d.arguments.length===13);
 for(let i=0;i<13;i++)check("unchanged argument"+(i+1),same(d.arguments[i],parent.arguments[i]));
 check("parent full conclusion literal prefix",d.result.startsWith(parent.result+" ∧\n      "));
 check("all physical profile fields listed",types.appended_physical_fields.length===27);
 const expected=[
 "columnSum x L 4=0","columnSum y L 4=0","columnSum z L 4=1",
 "carry (columnSum x L) 5=0","carry (columnSum y L) 5=0","carry (columnSum z L) 5=0",
 "carry (columnSum x L) (L-5)=0","carry (columnSum y L) (L-5)=0","carry (columnSum z L) (L-5)=0",
 "carry (columnSum r (L-1)) 5=1","carry (columnSum r (L-1)) ((L-1)-5)=1",
 "columnSum x L 5≤2","columnSum r (L-1) 5=9+columnSum x L 5",
 "carry (columnSum r (L-1)) 6=1",
 "carry (columnSum x L) 6=0","carry (columnSum y L) 6=0","carry (columnSum z L) 6=0",
 "columnSum y L 5=2*columnSum x L 5+carry (columnSum x L) (L-6)",
 "columnSum z L 5=4*columnSum x L 5+2*carry (columnSum x L) (L-6)+carry (columnSum y L) (L-6)",
 "columnSum q L 5=8*columnSum x L 5+4*carry (columnSum x L) (L-6)+2*carry (columnSum y L) (L-6)+carry (columnSum z L) (L-6)",
 "carry (columnSum x L) (L-6)≤1","carry (columnSum y L) (L-6)≤1","carry (columnSum z L) (L-6)≤1",
 "carry (columnSum r (L-1)) ((L-1)-6)≤1",
 "columnSum x L 5=0→carry (columnSum r (L-1)) ((L-1)-6)=1",
 "columnSum z L 5+carry (columnSum z L) (L-6)≤9",
 "columnSum x L 5=2→carry (columnSum x L) (L-6)=0∧carry (columnSum y L) (L-6)+carry (columnSum z L) (L-6)≤1"];
 function logical(raw){const r=P.parseExpression(raw).root;const rec=n=>n.kind==="atom"?P.normalized(n.raw):n.kind==="∀"||n.kind==="∃"?[n.kind,P.normalized(n.binder),rec(n.body)]:[n.kind,rec(n.left),rec(n.right)];return rec(r);}
 const appended=d.result.slice((parent.result+" ∧\n      ").length),fields=P.flattenRight(P.parseExpression(appended).root,"∧");
 for(let i=0;i<27;i++)check("actual physical field"+(i+1),same(logical(fields[i].raw),logical(expected[i]))&&types.appended_physical_fields[i]===fields[i].raw);
 check("no independent bit or row binder",!d.arguments.some(a=>/alpha|beta|gamma|X/.test(a.name))&&!/\b(?:alpha|beta|gamma)\b/.test(d.result));
 const audit=P.declaration(F.audit.content.replace(/^example/m,"theorem audit"),"audit");
 check("full imported13 header literal",audit.header===d.header.replace("theorem "+name,"theorem audit"));
 check("complete imported application",F.audit.content.includes("T L e q z y x r hT hq hDonor hq4 he")&&count(audit.proof,ns+"."+name)===1);
 check("imported axioms request",F.audit.content.includes("#print axioms "+ns+"."+name));
 check("full type header and result",types.full_header===d.header&&types.result===d.result&&same(types.arguments,d.arguments));
 check("type parent literal",types.parent_full_header===parent.header&&types.parent_full_result===parent.result);
 check("API single full13",api.endpoints.length===1&&api.endpoints[0].name===ns+"."+name&&api.endpoints[0].full_header===d.header&&api.endpoints[0].explicit_arguments===13&&api.source.git_blob===F.source.git_blob&&api.audit.git_blob===F.audit.git_blob);
 function finalTuple(raw,needle){const a=raw.lastIndexOf(needle),b=raw.indexOf("⟩",a);return raw.slice(a+needle.length,b).split(",").map(x=>x.trim());}
 const oldTuple=finalTuple(I.parent.source.content,"  exact ⟨"),newTuple=finalTuple(s,"  exact ⟨hDonorOld,");
 const fullNew=["hDonorOld",...newTuple];
 const renamedOld=oldTuple.map(x=>I.constructor_alpha[x]||x);
 check("all sixteen parent constructor bindings",oldTuple.length===16&&same(fullNew.slice(0,16),renamedOld));
 const tail=["hx4","hy4","hz4","hxl5","hyl5","hzl5","hxh5","hyh5","hzh5","hrl5","hrh5","hXBound","hr5","hrl6","hxl6","hyl6","hzl6","hxy","hzFormula","hqFormula","hAlpha","hBeta","hGamma","hRHigh6","hZeroCut","hzRange","hTwoCuts"];
 check("all forty-three terms bound",fullNew.length===43&&same(fullNew.slice(16),tail));
 check("sole proof-name alpha change disclosed",same(I.constructor_alpha,{he0:"heZero"}));
 const donor=s.match(/obtain ⟨([^⟨]*?)⟩ := hDonorCopy/);
 check("thirty-eight SAME donor fields",donor&&donor[1].split(",").length===38&&s.includes("have hDonorCopy := hDonorOld"));
 for(const sup of api.public_suppliers){const nm=sup.endpoint.split(".").pop(),decl=P.declaration(I.source_closure_bodies[sup.module],nm);check("complete supplier interface "+nm,decl.header===sup.full_header&&same(decl.arguments,sup.arguments)&&decl.result===sup.full_result&&decl.arguments.length===sup.arity);check("single public supplier use "+nm,count(d.proof,nm)===1);}
 const fd=I.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
 for(const row of api.foundation_interfaces){const z=P.declaration(fd,row.name);check("accepted Foundation signature "+row.name,z.header===row.full_header&&z.arguments.length===row.explicit_arguments);}
 const h=P.declaration(s,"nongrowing_zero_port_cell");
 check("one private ordinary helper",api.private_helpers.length===1&&api.private_helpers[0].full_header===h.header&&h.arguments.length===8&&s.includes(api.private_helpers[0].body));
 for(const t of [
 "have hback := (folded_carry_transition a W i hi ha.2.2.2.1).2",
 "have hbackZero : 0 = (a i + carry a (W-(i+1))) / 10",
 "have hRange : a i + carry a (W-(i+1)) ≤ 9 := by omega",
 "change (a i + carry a i) / 10 = 0",
 "have hemit := next_column_no_overflow a W i hi ha.2.2.2.1 hNG",
 "have hL7 : 7 ≤ L := by omega",
 "three_nongrowing_fifth_columns\n      (columnSum x L) (columnSum y L) (columnSum z L) L 0",
 "((hzColumns 4 (by omega)).trans hq4two) (by decide)",
 "have hx4 : columnSum x L 4 = 0 := hx4raw",
 "have hy4 : columnSum y L 4 = 0 := hy4raw",
 "have hz4 : columnSum z L 4 = 1 := hz4raw",
 "rw [hi4, hr4, hrh4] at hrBack4",
 "nongrowing_zero_port_cell (columnSum x L) L 5 hxAdm (by omega) hxNG hxl5 hxh5",
 "nongrowing_zero_port_cell (columnSum y L) L 5 hyAdm (by omega) hyNG hyl5 hyh5",
 "nongrowing_zero_port_cell (columnSum z L) L 5 hzAdm (by omega) hzNG hzl5 hzh5",
 "(hxColumns 5 (by omega)).symm.trans hxOut",
 "(hyColumns 5 (by omega)).symm.trans hyOut",
 "(hzColumns 5 (by omega)).symm.trans hzOut",
 "simpa only [show 4+1=5 from rfl, hi4, hr4, hrh5] using hdelay",
 "rw [hrColumns 5 (by omega), hrl5, hdelay0, Nat.add_zero] at hEmission",
 "rw [hi5, hrh5] at hrBack5",
 "have hr5Bound := hrAdm.2.2.1 5 (by omega)",
 "have hr5 : columnSum r (L-1) 5 = 9 + columnSum x L 5 := by omega",
 "intro hZero\n    omega",
 "intro hTwo\n    constructor <;> omega"
 ])check("physical proof obligation "+t,s.includes(t));
 const coeff=I.symbolic_coefficients,add=(a,b)=>a.map((v,i)=>v+b[i]),mul=(a,n)=>a.map(v=>v*n);
 check("symbolic first formula",same(coeff.y,[2,1,0,0,0]));
 check("symbolic second formula",same(coeff.z,add(mul(coeff.y,2),[0,0,1,0,0])));
 check("symbolic third formula",same(coeff.q,add(mul(coeff.z,2),[0,0,0,1,0])));
 check("no scalar assignments",coeff.assignments_enumerated===0);
 const clean=P.maskComments(s);
 for(const t of ["sorry","admit","axiom","unsafe","native_decide","by_contra","norm_num","canonical_exists","representation_next","Source35RetainedDonorFifth"])check("absent unrequested token "+t,!new RegExp("\\b"+t+"\\b").test(clean));
 check("no resource override",!/\bmaxHeartbeats\b|\bmaxRecDepth\b/.test(clean)&&clean.includes("set_option autoImplicit false")&&clean.includes("set_option Elab.async false"));
 const imports=raw=>[...raw.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/)),seen=new Set();
 check("minimal24-node35-edge closure",graph.nodes.length===24&&graph.edges.length===35&&Object.keys(I.source_closure_bodies).length===24);
 for(const n of graph.nodes){const raw=I.source_closure_bodies[n.module];check("source identity "+n.module,match(raw,n));check("exact imports "+n.module,same(imports(raw),n.imports));check("topological closure "+n.module,n.imports.every(x=>x==="Std"||seen.has(x)));seen.add(n.module);}
 check("complete graph edge list",same(graph.edges,graph.nodes.flatMap(n=>n.imports.filter(x=>x!=="Std").map(x=>({from:n.module,to:x})))));
 check("topological order literal",same(graph.topological_order,graph.nodes.map(x=>x.module)));
 check("babc selected only",id(I.source_closure_bodies["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"&&graph.selected_donor_definition==="babc3348d95c38e983c948a7913ece850b6a7bda"&&!graph.original88_f2aad_overlay&&!graph.nodes.some(n=>n.git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"));
 check("no original18 module",!graph.nodes.some(x=>/Original88|RetainedDonorFifth$/.test(x.module)));
 check("bounded existing API scan",I.held_api_scan.length===11&&I.held_api_scan.every(x=>x.public_headers.length>0&&x.source.git_blob));
 check("eight mathematical review records",I.mathematical_read.length===8&&I.mathematical_read.every(x=>x.claim&&x.evidence));
 check("source-only and no global claim",I.qualification.source_only&&!I.qualification.original12_projection&&!I.qualification.original18_specialization&&!I.qualification.independent_realizability);
 check("no runtime/host/provider action",Object.values(I.operations).every(x=>x===false)&&graph.native_run===null&&graph.runtime_base===null&&graph.provider_carrier===null&&api.native_run===null);
 check("context contract unchanged callers",same(contract.arguments,parent.arguments)&&contract.caller==="Exact e90 full13; no extra caller premise");
 return{status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass),scope:{new_sources:1,public_endpoints:1,explicit_arguments:13,old_donor_fields:38,retained_parent_terms:16,appended_physical_facts:27,current_constructor_terms:43,source_nodes:24,source_edges:35},inverse:{complete_creations:7,header_correspondences:2,normalization_pairs:1,stages,positions},native_executed:false,scalar_assignments:0,results:checks};
}
