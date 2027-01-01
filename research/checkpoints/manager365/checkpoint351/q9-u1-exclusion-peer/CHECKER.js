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
 eq("contracts/roles",defs.length,102);eq("contracts/distinct",new Set(defs.map(x=>x.qualified)).size,100);
 eq("contracts/evidence-roles",evidence.contract_roles.length,102);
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
 eq("audit/public/inventory",counts(pub),[2,35,1,1]);eq("audit/full/inventory",counts(full),[445,4411,257,251]);eq("audit/parent/inventory",counts(parent),[443,4376,256,250]);
 eq("audit/full/unique",new Set(full.map(x=>x.query)).size,445);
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
 const own=["HighNinePositiveRExcludedData","high_nine_positive_r_excluded_from_older_history"].map(c.contract),ns=own[0].namespace;
 const opens=[...new Set(I.source.match(/^open .+$/gm)||[])].concat("open "+ns);
 const example=d=>(d.kind==="theorem"?"example\n    ":"example ")+d.binders+" :\n    "+(d.kind==="theorem"?d.type:d.qualified+" "+d.args.join(" ")+" ↔\n    ("+c.clean(d.body)+")")+" := by\n  "+(d.kind==="theorem"?"exact "+d.qualified+" "+d.args.join(" "):"exact Iff.rfl");
 const section=opens.join("\n")+"\n\n"+own.map(d=>example(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
 eq("audit/independent-public-reconstruction",H.ident(I.public),H.ident("import P196."+ns+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+section));
 eq("audit/independent-full-reconstruction",H.ident(I.full),H.ident("import P196."+ns+"\n\n"+I.parent_full+"\n/- Additive SAME count1 U1/R10 entry exclusion from original before-history; all parent assertions remain literal. -/\n"+section));
 eq("audit/full/queries",(I.full.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),full.map(x=>x.query));
 eq("audit/section",H.ident(section),JSON.parse(I.inverse).audits.own_section);
 c.pub=pub;c.full=full;
}

function inspectSource(c){
 const {I,H,E,R,eq,yes}=c, inv=JSON.parse(I.inverse),s=c.contract("high_nine_positive_r_excluded_from_older_history"),p=c.contract("high_nine_positive_r_from_older_history"),d=c.contract("HighNinePositiveRExcludedData");
 const occurs=(a,b)=>a.split(b).length-1;
 eq("original17/binders",s.binders,p.binders);eq("original17/args",s.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
 yes("original17/whole-parent-first",s.type.startsWith("("+p.type+") ∧\n"));
 eq("new-data/whole-parent-first",c.split(d.body)[0],"HighNinePositiveRHistoryData L W P J a r u v q h p g b c e f s count");
 eq("new-data/guard",c.split(d.body)[1],"(u s = 1 → r s ≠ 10)");
 eq("public/one-parent-call",occurs(s.body,"high_nine_positive_r_from_older_history"),1);
 yes("public/same-returned-data",s.body.includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
 yes("public/same-count-and-profile",s.body.includes("obtain ⟨countOne, profile⟩ := data.2 one ten"));
 yes("public/same-private-call",s.body.includes("(i + 2 * count) i k old before highExit index sameExit profile"));
 const raw=R.maskLeanPreservingLength(I.source);
 eq("source/imports",raw.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNinePositiveRHistory"]);
 yes("source/strict-options",I.source.includes("set_option autoImplicit false\nset_option Elab.async false"));
 yes("source/no-sorry-axiom-unsafe",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(raw));
 yes("source/no-native-eval",!/\b(?:native_decide|run_tac)\b|#eval/.test(raw));
 let forward=inv.source.template,reverse=I.source;
 for(const x of inv.source.copies){
  eq("inverse/"+x.name+"/literal-owner",x.declaration,c.clean(E.apiDecl(I.parent_source,x.name,inv.source.parent_type.owner.git_blob).declaration));
  eq("inverse/"+x.name+"/identity",H.ident(x.declaration),x.identity);eq("inverse/"+x.name+"/token-count",occurs(forward,x.placeholder),1);eq("inverse/"+x.name+"/source-count",occurs(reverse,x.declaration),1);
  forward=forward.replace(x.placeholder,x.declaration);reverse=reverse.replace(x.declaration,x.placeholder);
 }
 eq("inverse/parent-type",inv.source.parent_type.body,p.type);
 eq("inverse/parent-token-count",occurs(forward,inv.source.parent_type.placeholder),1);
 forward=forward.replace(inv.source.parent_type.placeholder,p.type);reverse=reverse.replace(p.type,inv.source.parent_type.placeholder);
 eq("inverse/forward",H.ident(forward),H.ident(I.source));eq("inverse/reverse",H.ident(reverse),H.ident(inv.source.template));
 const a=inv.literal_actual_A_prefix;eq("A/prefix-identity",H.ident(a.body),a.identity);yes("A/prefix-in-parent",I.parent_source.includes(a.body));yes("A/prefix-in-selected",c.contract("actual_entry_prior_bound").body.includes(a.body));
 const fields=c.split(c.contract("EightSeventeenCarryData").body);eq("supply/G5-index24",fields[24],"g 5 = 9");eq("supply/G6-index31",fields[31],"g 6 = 9");
 const lower=c.contract("actual_count_one_positive_r_impossible").body,upper=c.contract("actual_entry_prior_bound").body;
 yes("room/i-four-before-s-six",lower.indexOf("have iFour")<lower.indexOf("have sSix"));
 yes("room/s-six-before-before",lower.indexOf("have sSix")<lower.indexOf("before (i - 4)"));
 yes("room/s-six-before-maps",lower.indexOf("have sSix")<lower.indexOf("folded_carry_transition"));
 const anchors=[
  "have low : GrowingCoupledLowExit W P q h p g (3 + k) := highExit.2.1",
  "have gLow : g (3 + k) ≤ 4 := low.1.1.1","have jFive : 3 + k = 5 := by omega","have jSix : 3 + k = 6 := by omega",
  "have beforeIndex : 3 + (i - 4) = s - 3 := by omega","rw [beforeIndex] at earlierNine",
  "have earlierGNine : g (s - 3) = 9 := earlierNine.1.1.1","rcases old.1.1.1 with",
  "have qPrevious := folded_carry_transition q W (s - 4)","have qEmitted := actual_growing_eq W q (s - 3)",
  "have previousFlat : FlatNineAt P h p g (s - 3)","have qModes : q (s - 4) = 1 ∨ q (s - 4) = 10",
  "q (s - 4) = 10 ∧ u (s - 4) = 1 ∧ v (s - 4) = 4","carry u (s - 4) = 1 ∧ carry v (s - 4) = 1",
  "carry u (W - (s - 4)) = 0 ∧ carry v (W - (s - 4)) = 0","have rCell := actual_ng_cell W r (s - 4)",
  "have upper := actual_entry_prior_bound","have uPrior := folded_carry_transition u W (s - 5)",
  "have rPrior := actual_ng_cell W r (s - 5)","have lower : 14 ≤ r (s - 5)","rw [previousIndex] at upper"
 ];
 anchors.forEach((a,i)=>yes("source/actual-join/"+i,lower.includes(a)));
 yes("scope/no-w-high-cast",!lower.includes("HighDirectFlatUVTenAt W P q h p g u v (s - 4)"));
 yes("scope/no-w-flat-cast",!lower.includes("FlatNineAt P h p g (s - 4)"));
 yes("growing/shifted-outer-cut",c.contract("actual_growing_cell").type.includes("carry a (L - (i - 1))"));
 yes("A/both-previous-quotients",upper.includes("have previousLow := aPrevious.1")&&upper.includes("have previousBack := aPrevious.2"));
 yes("A/real-prior-bound",upper.includes("have prior := actual_prior_digit_bounds")&&upper.includes("rw [aEarlier.1] at prior"));
}

function inspectCustody(c){
 const {I,H,eq,yes}=c,math=JSON.parse(I.peer_math),hist=JSON.parse(I.peer_history);
 eq("math/topics",math.topics.length,42);eq("math/selected",math.selected,H.ident(I.source));
 for(const t of math.topics)eq("math/topic/"+t.id,t.result,"PASS_SOURCE_INSPECTION");
 for(const x of math.symbolic_rearrangements)eq("symbolic/"+x.id,x.left.map((v,i)=>v-x.right[i]),x.difference);
 const pc=JSON.parse(I.parent_peer_complete),pr=JSON.parse(I.parent_peer_receipt);
 eq("parent-peer/complete",pr.complete,H.ident(I.parent_peer_complete));eq("parent-peer/decision",pr.decision,H.ident(I.parent_peer_decision));eq("parent-peer/source",pr.selected_source,H.ident(I.parent_source));
 eq("parent-peer/checks",pr.counts.independent,2802);eq("parent-peer/failed",pr.counts.failed,0);
 for(const r of pc.records)eq("parent-peer/member/"+r.path,H.ident(r.body),r.identity);
 const routing=JSON.parse(I.review_routing);
 eq("routing/reviewer",routing.current_reviewer,"/root/w20_failure_triage");eq("routing/history",routing.pending_at_construction_preserved,true);eq("routing/no-source-change",routing.source_audits_api_changed,false);
 eq("history/candidate-unchanged",hist.all_candidate_bytes_unchanged,true);yes("history/null-body",hist.events.some(x=>x.status==="REVIEWER_ONLY_EXCEPTION"));yes("history/comment-span",hist.events.some(x=>x.status==="REVIEWER_ONLY_COMMENT_SPAN_OBSERVATION"));
 const am=JSON.parse(I.author_inputs),ai=Object.fromEntries(am.inputs.map(x=>[x.key,c.need(I,x.key)]));
 const ar=Function("return ("+I.author_checker+")")()(ai,am);
 eq("author/reproduced-report",H.ident(JSON.stringify(ar,null,2)+"\n"),H.ident(I.author_report));
 eq("author/reproduced-count",ar.total,7654);eq("author/reproduced-failed",ar.failed,0);
}

function reviewFFCCA(I,M){
 "use strict";
 const need=(o,k)=>{if(!Object.prototype.hasOwnProperty.call(o,k)||o[k]===undefined)throw Error("Missing named input "+k);return o[k];};
 const h=JSON.parse(need(I,"independent_helper")),H=Function(h.H)(),E=Function(h.E+";return {apiDecl,binderArgs};")(),R=Function(h.R+";return {maskLeanPreservingLength};")(),P=Function(need(I,"independent_audit_reader"))();
 const tests=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);tests.push({id,pass,...(pass?{}:{observed:a,expected:b})});return pass;},yes=(id,b)=>eq(id,!!b,true);
 const clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const split=s=>{let depth=0,last=0,quantified=false,out=[];for(let i=0;i<s.length;i++){const k=s[i];if("([{⟨".includes(k))depth++;else if(")]}⟩".includes(k))depth--;else if((k==="∀"||k==="∃")&&depth===0)quantified=true;else if(k==="∧"&&depth===0&&!quantified){out.push(s.slice(last,i).trim());last=i+1;}}out.push(s.slice(last).trim());return out;};
 const c={I,M,H,E,R,P,need,eq,yes,clean,norm,split};
 inspectContracts(c);inspectAudits(c);inspectSource(c);inspectCustody(c);
 const counts={total:tests.length,passed:tests.filter(t=>t.pass).length,failed:tests.filter(t=>!t.pass).length,contract_roles:102,distinct_declarations:100,mathematical_topics:42,author_comparisons:7654,author_members:17,inputs:M.inputs.length,public:[2,35,1],full:[445,4411,257],terminal_rfl_subset:251};
 return {schema:"p196.independent_ffcca_source_data_report.v1",status:counts.failed?"REVIEW_FINDING":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:H.ident(I.source),counts,tests,execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,branch:false,enumeration:false}};
}

return reviewFFCCA;
