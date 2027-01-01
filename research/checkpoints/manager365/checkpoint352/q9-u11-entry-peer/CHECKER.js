function inspectContracts(c){
 const {I,M,H,E,R,eq,yes,need}=c,A=JSON.parse(I.api),C=JSON.parse(I.author_complete),receipt=JSON.parse(I.author_receipt);
 const ownerBodies=new Map();
 for(const x of M.inputs){const body=need(I,x.key);eq("input/"+x.key,H.ident(body),x.identity);ownerBodies.set(x.identity.git_blob,body);}
 eq("selected/source",H.ident(I.source),M.selected);
 eq("author/receipt/complete",receipt.complete,H.ident(I.author_complete));
 eq("author/member-count",C.members.length,17);
 for(const m of C.members){eq("author/member/"+m.path,H.ident(m.body),m.identity);const r=receipt.members.find(x=>x.path===m.path);if(!r)throw Error("Missing author receipt member "+m.path);eq("author/receipt/"+m.path,r.identity,m.identity);}
 for(const k of ["source","public","full","api","inverse"])eq("author/selected/"+k,C.selected[k],H.ident(I[k]));
 const defs=[...A.own_declarations,...A.supplied_and_used_contracts], evidence=JSON.parse(I.peer_contracts), raw=[];
 eq("contracts/roles",defs.length,104);eq("contracts/distinct",new Set(defs.map(x=>x.qualified)).size,101);
 eq("contracts/evidence-roles",evidence.contract_roles.length,104);
 for(let i=0;i<defs.length;i++){
  const d=defs[i],owner=ownerBodies.get(d.owner);if(typeof owner!=="string")throw Error("Missing exact defining owner "+d.owner);
  const x=E.apiDecl(owner,d.name,d.owner);raw.push(x);
  for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"]){
   eq("contract/"+i+"/"+k,x[k],d[k]);eq("evidence/"+i+"/"+k,x[k],evidence.contract_roles[i][k]);
  }
  yes("contract/"+i+"/full-source-span",owner.includes(x.declaration));
  if(x.body===null){
   eq("recursive/name",x.qualified,"DecimalDigits.carry");
   eq("recursive/declaration",x.declaration,"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
  } else eq("contract/"+i+"/clean-mathematical-body",c.clean(x.body),c.clean(d.body));
 }
 c.A=A;c.C=C;c.defs=raw;c.evidence=evidence;c.ownerBodies=ownerBodies;
 c.contract=name=>{const xs=raw.filter(x=>x.name===name);if(!xs.length)throw Error("Missing contract "+name);if(xs.some(x=>x.declaration!==xs[0].declaration))throw Error("Ambiguous contract "+name);return xs[0];};
 for(const f of evidence.field_maps){const d=c.contract(f.name);eq("field-map/"+f.name+"/owner",f.owner,d.owner);eq("field-map/"+f.name+"/body",f.body,d.body);eq("field-map/"+f.name+"/fields",f.fields,c.split(d.body).map((text,index)=>({index,text})));}
 eq("field-map/existential-count-scope",evidence.field_maps.find(x=>x.name==="HighDirectFlatExitData").fields.length,4);
}

function inspectAudits(c){
 const {I,P,H,eq,yes}=c,pub=P.blocks(I.public),full=P.blocks(I.full),parent=P.blocks(I.parent_full);
 const esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const counts=bs=>{const direct=bs.filter(b=>new RegExp("^exact @?"+esc(b.query)+"(?:\\s|$)").test(b.proof)).length;return [bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.length-direct,bs.filter(b=>/exact (?:Iff\.)?rfl\s*$/.test(b.proof)).length];};
 eq("audit/public/inventory",counts(pub),[3,47,2,2]);eq("audit/full/inventory",counts(full),[448,4458,259,253]);eq("audit/parent/inventory",counts(parent),[445,4411,257,251]);
 eq("audit/full/unique",new Set(full.map(x=>x.query)).size,448);
 const fm=new Map(full.map(x=>[x.query,x]));
 parent.forEach((p,i)=>{for(const k of ["query","binders","args","type","proof","block"])eq("audit/parent/"+i+"/"+k,full[i][k],p[k]);});
 for(const p of pub){const f=fm.get(p.query);if(!f)throw Error("Missing public audit "+p.query);for(const k of ["binders","args","type","proof","block"])eq("audit/public/"+p.query+"/"+k,f[k],p[k]);}
 const seen=new Set();
 for(const d of c.defs){
  if(d.header.startsWith("private ")||seen.has(d.qualified))continue;seen.add(d.qualified);
  const b=fm.get(d.qualified);if(!b)throw Error("Missing full audit "+d.qualified);
  eq("audit/contract/"+d.qualified+"/binders",b.binders,d.binders);eq("audit/contract/"+d.qualified+"/args",b.args,d.args);
  yes("audit/contract/"+d.qualified+"/namespace",b.opens.includes(d.namespace));
  const call=d.qualified+(d.args.length?" "+d.args.join(" "):"");
  if(d.kind==="theorem"){
   eq("audit/contract/"+d.qualified+"/type",b.type,d.type);
   yes("audit/contract/"+d.qualified+"/application",c.clean(b.proof)==="exact "+call||c.clean(b.proof)==="exact @"+call);
  }else if(d.qualified==="DecimalDigits.carry"){
   eq("audit/carry/type",b.type,"DecimalDigits.carry q = (fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
   eq("audit/carry/proof",b.proof,"funext n\n  cases n <;> rfl");
  }else{
   eq("audit/contract/"+d.qualified+"/complete-body",c.norm(b.type),c.norm(call+" "+(d.type==="Prop"?"↔":"=")+"\n    ("+d.body+")"));
   eq("audit/contract/"+d.qualified+"/body-proof",b.proof,d.type==="Prop"?"exact Iff.rfl":"exact rfl");
  }
 }
 const own=["HighNineU11ZeroEntranceAt","HighNineU11ZeroEntranceData","high_nine_u11_zero_entrance_from_older_history"].map(c.contract),ns=own[0].namespace;
 const opens=[...new Set(I.source.match(/^open .+$/gm)||[])].concat("open "+ns);
 const example=d=>(d.kind==="theorem"?"example\n    ":"example ")+d.binders+" :\n    "+(d.kind==="theorem"?d.type:d.qualified+" "+d.args.join(" ")+" ↔\n    ("+c.clean(d.body)+")")+" := by\n  "+(d.kind==="theorem"?"exact "+d.qualified+" "+d.args.join(" "):"exact Iff.rfl");
 const section=opens.join("\n")+"\n\n"+own.map(d=>example(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
 eq("audit/independent-public-reconstruction",H.ident(I.public),H.ident("import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+section));
 eq("audit/independent-full-reconstruction",H.ident(I.full),H.ident("import P196."+ns+"\n\n"+I.parent_full+"\n/- Additive SAME U11/sigma0/rho0 entrance restriction; both actual A1/10 choices and every parent assertion remain literal. -/\n"+section));
 eq("audit/full/queries",(I.full.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),full.map(x=>x.query));
 eq("audit/section",H.ident(section),JSON.parse(I.inverse).audits.own_section);
 c.pub=pub;c.full=full;
}

function inspectDcaedfSource(c){
 const {I,H,E,R,eq,yes}=c,inv=JSON.parse(I.inverse),s=c.contract("high_nine_u11_zero_entrance_from_older_history"),p=c.contract("high_nine_positive_r_excluded_from_older_history"),d=c.contract("HighNineU11ZeroEntranceData"),at=c.contract("HighNineU11ZeroEntranceAt"),core=c.contract("actual_u11_zero_entrance");
 const occurs=(a,b)=>a.split(b).length-1;
 eq("original17/binders",s.binders,p.binders);eq("original17/args",s.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
 yes("public/whole-parent-first",s.type.startsWith("("+p.type+") ∧\n"));
 eq("data/parent-first",c.split(d.body)[0],"HighNinePositiveRExcludedData L W P J a r u v q h p g b c e f s count");
 eq("data/three-guards",c.split(d.body)[1],"(u s = 11 → carry r (s + 1) = 0 → carry r s = 0 →\n    count = 1 ∧ HighNineU11ZeroEntranceAt L W P a r u v q h p g s)");
 eq("profile/retained-first",c.split(at.body)[0],"HighNineU11SigmaZeroProfile L W P a r u v q h p g s");
 eq("profile/fields",c.split(at.body).length,9);
 eq("profile/rho-zero",c.split(at.body)[1],"carry r s = 0");eq("profile/room",c.split(at.body)[2],"6 ≤ s");
 eq("profile/actual-flat-position",c.split(at.body)[3],"FlatNineAt P h p g (s - 3)");
 yes("profile/both-A-choices",at.body.includes("a (s - 5) = 1 + 9 * carry a (s - 4)"));
 eq("public/one-parent-call",occurs(s.body,"high_nine_positive_r_excluded_from_older_history"),1);
 yes("public/same-parent-selection",s.body.includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
 yes("public/profile-from-same-data",s.body.includes(":= data.1.1")&&s.body.includes("have profile := base.2 eleven sigmaZero"));
 yes("public/same-core-arguments",s.body.includes("(i + 2 * count) i k count old before highExit positive rfl sameExit walk profile rhoZero"));
 const raw=R.maskLeanPreservingLength(I.source);
 eq("source/imports",raw.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNinePositiveRExclusion"]);
 yes("source/strict-options",I.source.includes("set_option autoImplicit false\nset_option Elab.async false"));
 yes("source/no-unproved-or-native",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b|#eval/.test(raw));
 let forward=inv.source.template,reverse=I.source;
 eq("copies/count",inv.source.copies.length,5);
 for(const x of inv.source.copies){
  eq("copy/"+x.name+"/literal-donor",x.declaration,c.clean(E.apiDecl(I.parent_source,x.name,inv.source.parent_type.owner.git_blob).declaration));
  eq("copy/"+x.name+"/identity",H.ident(x.declaration),x.identity);eq("copy/"+x.name+"/unique-template",occurs(forward,x.placeholder),1);eq("copy/"+x.name+"/unique-source",occurs(reverse,x.declaration),1);
  forward=forward.replace(x.placeholder,x.declaration);reverse=reverse.replace(x.declaration,x.placeholder);
 }
 eq("inverse/whole-parent-type",inv.source.parent_type.body,p.type);
 eq("inverse/parent-token",occurs(forward,inv.source.parent_type.placeholder),1);
 forward=forward.replace(inv.source.parent_type.placeholder,p.type);reverse=reverse.replace(p.type,inv.source.parent_type.placeholder);
 eq("inverse/forward",H.ident(forward),H.ident(I.source));eq("inverse/reverse",H.ident(reverse),H.ident(inv.source.template));
 const fields=c.split(c.contract("EightSeventeenCarryData").body);eq("field/G5",fields[24],"g 5 = 9");eq("field/G6",fields[31],"g 6 = 9");
 eq("profile/sigma-fields",c.split(c.contract("HighNineU11SigmaZeroProfile").body).length,20);
 const b=core.body,anchors=[
  "have retainedProfile := profile",
  "have low : GrowingCoupledLowExit W P q h p g (3 + k) := highExit.2.1",
  "have gLow : g (3 + k) ≤ 4 := low.1.1.1",
  "have sSix : 6 ≤ s := by",
  "have jFive : 3 + k = 5 := by omega",
  "have jSix : 3 + k = 6 := by omega",
  "have earlierNine := before (s - 6) (by omega)",
  "have beforeIndex : 3 + (s - 6) = s - 3 := by omega",
  "rcases seventeen with ⟨_, _, _, _, _, rhoOne, _⟩",
  "have aSelected := zeroA rhoZero",
  "have aZCell := actual_growing_cell L a (s - 3)",
  "have aWQuotients := folded_carry_transition a L (s - 4)",
  "have aEight : a (s - 4) = 8 ∧ carry a (L - (s - 4)) = 0",
  "have aWCell := actual_growing_cell L a (s - 4)",
  "have aPrior := folded_carry_transition a L (s - 5)",
  "have rLower : 8 ≤ r (s - 4)",
  "have actualPreviousBack := aPrior.2",
  "have qEmitted := actual_growing_eq W q (s - 3)",
  "have hLower : 8 ≤ h (s - 3)",
  "have previousFlat : FlatNineAt P h p g (s - 3)",
  "have qModes : q (s - 4) = 1 ∨ q (s - 4) = 10",
  "q (s - 4) = 1 ∧ u (s - 4) = 9 ∧ v (s - 4) = 0",
  "q (s - 4) = 10 ∧ u (s - 4) = 11 ∧ v (s - 4) = 4",
  "have rCell := actual_ng_cell W r (s - 4)",
  "rw [wNext, mapR (s - 4) (by omega), rZero, rBackOne] at rCell",
  "rw [ten.2.1] at rCell",
  "a (s - 5) = 1 + 9 * carry a (s - 4)",
  "have countTwo : 2 ≤ count := by omega",
  "have earlier := walk (count - 2) (by omega)",
  "have earlierIndex : i + 2 * (count - 2) = s - 4 := by omega",
  "have qTen : q (s - 4) = 10 := earlier.1.2.2.2.1",
  "have qOne : q (s - 4) = 1 := wState.1.1",
  "exact ⟨countOne, retainedProfile, rhoZero, sSix, previousFlat,"
 ];
 anchors.forEach((a,i)=>yes("actual-join/"+i,b.includes(a)));
 yes("room/six-before-before",b.indexOf("have sSix")<b.indexOf("before (s - 6)"));
 yes("room/six-before-A-cell",b.indexOf("have sSix")<b.indexOf("have aZCell"));
 yes("bound/A-before-R-alternative",b.indexOf("have rLower")<b.indexOf("have wState"));
 yes("count/at-least-two-before-walk",b.indexOf("have countTwo")<b.indexOf("walk (count - 2)"));
 yes("same-H-P/no-earlier-flat-cast",!b.includes("FlatNineAt P h p g (s - 4)"));
 yes("same-H-P/no-earlier-high-cast",!b.includes("HighDirectFlatUVTenAt W P q h p g u v (s - 4)"));
 yes("growing/true-shifted-outer",c.contract("actual_growing_cell").type.includes("carry a (L - (i - 1))"));
}

function inspectDcaedfCustody(c){
 const {I,H,eq,yes}=c,math=JSON.parse(I.peer_math),history=JSON.parse(I.peer_history),dep=JSON.parse(I.peer_dependency);
 eq("math/topics",math.topics.length,42);eq("math/selected",math.selected,H.ident(I.source));
 for(const t of math.topics)eq("math/"+t.id,t.result,"PASS_SOURCE_INSPECTION");
 for(const x of math.symbolic_rearrangements)eq("symbolic/"+x.id,x.left.map((v,i)=>v-x.right[i]),x.difference);
 const pc=JSON.parse(I.parent_peer_complete),pr=JSON.parse(I.parent_peer_receipt);
 eq("parent-peer/complete",pr.complete,H.ident(I.parent_peer_complete));eq("parent-peer/decision",pr.decision,H.ident(I.parent_peer_decision));eq("parent-peer/source",pr.selected_source,H.ident(I.parent_source));
 eq("parent-peer/checks",pr.counts.total,6485);eq("parent-peer/failed",pr.counts.failed,0);
 for(const r of pc.records)eq("parent-peer/member/"+r.path,H.ident(r.body),r.identity);
 eq("dependency/parent-source",dep.parent_source,H.ident(I.parent_source));eq("dependency/selected-source",dep.selected_source,H.ident(I.source));
 eq("dependency/peer-decision",dep.closed_parent_peer.decision,H.ident(I.parent_peer_decision));eq("dependency/peer-complete",dep.closed_parent_peer.complete,H.ident(I.parent_peer_complete));eq("dependency/peer-receipt",dep.closed_parent_peer.receipt,H.ident(I.parent_peer_receipt));
 eq("dependency/pending-history-preserved",dep.pending_at_construction_preserved,true);eq("dependency/no-candidate-change",dep.source_audits_api_changed,false);
 eq("history/candidate-unchanged",history.all_candidate_bytes_unchanged,true);
 const reuse=JSON.parse(I.checker_reuse),origin=I.reuse_checker;
 eq("checker-reuse/origin",reuse.origin_checker,H.ident(origin));
 for(const f of reuse.reused_functions){
  const start=origin.indexOf("function "+(f.role==="contracts"?"inspectContracts":"inspectAudits")+"("),end=origin.indexOf("function "+(f.role==="contracts"?"inspectAudits":"inspectSource")+"(",start);
  if(start<0||end<=start)throw Error("Missing exact reuse span");
  const base=origin.slice(start,end).trimEnd();eq("checker-reuse/"+f.role+"/base",H.ident(base),f.base_identity);
  let selected=base;for(const x of f.changes){eq("checker-reuse/"+f.role+"/unique/"+x.before,selected.split(x.before).length-1,1);selected=selected.replace(x.before,x.after);}
  eq("checker-reuse/"+f.role+"/forward",H.ident(selected),f.selected_identity);
  let back=selected;for(const x of [...f.changes].reverse())back=back.replace(x.after,x.before);
  eq("checker-reuse/"+f.role+"/inverse",H.ident(back),H.ident(base));
 }
 const am=JSON.parse(I.author_inputs),ai=Object.fromEntries(am.inputs.map(x=>[x.key,c.need(I,x.key)]));
 const ar=Function("return ("+I.author_checker+")")()(ai,am);
 eq("author/saved-report",H.ident(JSON.stringify(ar,null,2)+"\n"),H.ident(I.author_report));eq("author/count",ar.total,4471);eq("author/failed",ar.failed,0);
}

function reviewDcaedf(I,M){
 "use strict";
 const need=(o,k)=>{if(!Object.prototype.hasOwnProperty.call(o,k)||o[k]===undefined)throw Error("Missing named input "+k);return o[k];};
 const h=JSON.parse(need(I,"independent_helper")),H=Function(h.H)(),E=Function(h.E+";return {apiDecl,binderArgs};")(),R=Function(h.R+";return {maskLeanPreservingLength};")(),P=Function(need(I,"independent_audit_reader"))();
 const tests=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);tests.push({id,pass,...(pass?{}:{observed:a,expected:b})});return pass;},yes=(id,b)=>eq(id,!!b,true);
 const clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const split=s=>{let depth=0,last=0,quantified=false,out=[];for(let i=0;i<s.length;i++){const k=s[i];if("([{⟨".includes(k))depth++;else if(")]}⟩".includes(k))depth--;else if((k==="∀"||k==="∃")&&depth===0)quantified=true;else if(k==="∧"&&depth===0&&!quantified){out.push(s.slice(last,i).trim());last=i+1;}}out.push(s.slice(last).trim());return out;};
 const c={I,M,H,E,R,P,need,eq,yes,clean,norm,split};
 inspectContracts(c);inspectAudits(c);inspectDcaedfSource(c);inspectDcaedfCustody(c);
 const counts={total:tests.length,passed:tests.filter(t=>t.pass).length,failed:tests.filter(t=>!t.pass).length,contract_roles:104,distinct_declarations:101,mathematical_topics:42,author_comparisons:4471,author_members:17,inputs:M.inputs.length,public:[3,47,2],full:[448,4458,259],terminal_rfl_subset:253};
 return {schema:"p196.independent_dcaedf_source_data_report.v1",status:counts.failed?"REVIEW_FINDING":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:H.ident(I.source),counts,tests,execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,branch:false,enumeration:false}};
}

return reviewDcaedf;
