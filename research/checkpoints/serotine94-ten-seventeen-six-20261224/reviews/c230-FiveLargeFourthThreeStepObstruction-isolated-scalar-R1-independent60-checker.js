function reviewMeasuredThreeStepRepair(s,provider,historicalPeer,incomingPeer,H){
 const checks=[],q=(id,x)=>checks.push({id,pass:Boolean(x)}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const ident=(raw,pin)=>H.git(raw)===pin.blob&&H.bytes(raw)===pin.bytes&&H.sha256(raw)===pin.sha256;
 const old=s.baseline.raw,neu=s.selected.raw,audit=s.unchanged_audit.raw,v=s.conservation.complete,prior=JSON.parse(s.original_source_contract.raw);
 const norm=x=>x.replace(/\s+/g," ").trim();
 function decs(t){const ms=[...t.matchAll(/^(private theorem|theorem|def) ([A-Za-z0-9_]+)\b/gm)];return ms.map((m,i)=>({kind:m[1],name:m[2],text:t.slice(m.index,i+1<ms.length?ms[i+1].index:t.indexOf("\nend ",m.index)).trimEnd()}));}
 function header(t){return t.slice(0,t.indexOf(" := by"));}
 function binders(h){const t=h.replace(/^(?:theorem\s+\S+|example)/,""),r=[];let i=0;while(i<t.length){if(t[i]===":")break;if(t[i]!=="("){i++;continue;}let d=1,j=i+1;for(;j<t.length&&d;j++){if(t[j]==="(")d++;if(t[j]===")")d--;}if(d)throw Error("binder");const b=t.slice(i+1,j-1);r.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return r;}
 q("baseline complete identity",ident(old,s.baseline.pin));q("selected complete identity",ident(neu,s.selected.pin));q("unchanged audit identity",ident(audit,s.unchanged_audit.pin));
 q("saved ordinary diagnostic identity",ident(s.measured_failure.ordinary_diagnostic.raw,s.measured_failure.ordinary_diagnostic.pin));
 q("original contract identity",ident(s.original_source_contract.raw,s.original_source_contract.pin));
 q("conservation complete identity",ident(JSON.stringify(v,null,2)+"\n",s.conservation.pin));
 q("baseline is original reviewed source",old===prior.source.complete_text&&eq(s.baseline.pin,prior.source.pin));
 q("audit entire original literal",audit===prior.audit.complete_text&&eq(s.unchanged_audit.pin,prior.audit.pin));
 q("exact failed source locations",old.split("\n")[100]==="    have pHead : p 0 = 11 := by omega"&&old.split("\n")[108]==="    have delayedBound : (11 + carry p (L - 1)) % 10 ≤ 2 := by omega");
 const diagnostic=s.measured_failure.ordinary_diagnostic.raw;
 q("actual two omega diagnostics",diagnostic.includes(".lean:101:32: error: omega could not prove the goal:")&&diagnostic.includes(".lean:109:62: error: omega could not prove the goal:")&&(diagnostic.match(/error:/g)||[]).length===2);
 q("recorded immutable candidate attribution",s.measured_failure.actual_evidence_commit.parents.length===1&&s.measured_failure.actual_evidence_commit.parents[0].sha===s.measured_failure.source_candidate);
 q("three bounded edits only",v.operations.length===3&&v.operations[0].kind==="insert_before_unique"&&v.operations.slice(1).every(x=>x.kind==="replace_unique"));
 let f=old;const positions=[];
 for(const x of v.operations){
  const needle=x.kind==="insert_before_unique"?x.anchor:x.before,at=old.indexOf(needle);
  positions.push(at===x.original_code_unit_start&&H.bytes(old.slice(0,at))===x.original_byte_start&&(x.kind==="insert_before_unique"?x.original_byte_length===0:H.bytes(x.before)===x.original_byte_length));
  if(f.split(needle).length!==2)throw Error("nonunique forward");
  f=f.replace(needle,x.kind==="insert_before_unique"?x.after+x.anchor:x.after);
 }
 q("original byte and code-unit positions",positions.every(Boolean));q("complete forward source",f===neu);
 for(const x of [...v.operations].reverse())f=x.kind==="insert_before_unique"?f.replace(x.after+x.anchor,x.anchor):f.replace(x.after,x.before);
 q("complete independent inverse",f===old&&H.bytes(f)===11006);
 let z=neu;for(const x of v.inverse_operations){if(z.split(x.before).length!==2)throw Error("nonunique inverse");z=z.replace(x.before,x.after);}
 q("author inverse independently reproduced",z===old);
 let outsideOld=old,outsideNew=neu;for(const x of v.operations){if(x.kind==="insert_before_unique")outsideNew=outsideNew.replace(x.after,"");else{outsideOld=outsideOld.replace(x.before,"");outsideNew=outsideNew.replace(x.after,"");}}
 q("10854 outside bytes literal",outsideOld===outsideNew&&H.bytes(outsideOld)===10854&&H.sha256(outsideOld)===v.outside.sha256);
 q("exact 707-byte delta",H.bytes(neu)-H.bytes(old)===707&&H.bytes(neu)===11713);
 const od=decs(old),nd=decs(neu),odef=od.filter(x=>x.kind==="def"),ndef=nd.filter(x=>x.kind==="def"),opub=od.filter(x=>x.kind==="theorem"),npub=nd.filter(x=>x.kind==="theorem"),priv=nd.filter(x=>x.kind==="private theorem");
 q("two public predicates literal",odef.length===2&&eq(odef,ndef));
 q("three public headers literal",opub.length===3&&npub.length===3&&opub.every((x,i)=>x.name===npub[i].name&&header(x.text)===header(npub[i].text)));
 q("two complete trailing proofs literal",opub.slice(1).every((x,i)=>x.text===npub[i+1].text));
 const ngStart="  · have emission0 := next_column_no_overflow p L 0 ha.1 ha.2.2.2.1 nongrowing",gStart="  · have growing : carry p L = 1 := by omega";
 const slice=(x,b,e)=>x.slice(x.indexOf(b),x.indexOf(e,x.indexOf(b)));
 q("entire nongrowing arm literal",slice(old,ngStart,gStart)===slice(neu,ngStart,gStart));
 const pubStart="theorem two_large_low_third_incoming\n";
 q("complete first-public prelude literal",slice(old,pubStart,ngStart)===slice(neu,pubStart,ngStart));
 const remain="    have residueBound := Nat.mod_lt (p 1 + 1)";
 q("remaining growing suffix literal",old.slice(old.indexOf(remain))===neu.slice(neu.indexOf(remain)));
 q("exactly two new private helpers",priv.length===2&&eq(priv.map(x=>x.name),["growing_head_two_scalar","eleven_bit_residue_le_two"])&&od.every(x=>x.kind!=="private theorem"));
 q("complete helper insertion",neu.includes(v.complete_new_helpers)&&v.complete_new_helpers===v.operations[0].after);
 q("head helper only Nat arithmetic",priv[0].text.includes("(X K H : Nat) (bit : H ≤ 1)")&&priv[0].text.includes("(high : 1 = (X + H) / 10)")&&priv[0].text.includes("(outer : 2 + 10 * K = X + 1) : X = 11 ∧ K = 1")&&!/\b(carry|Admissible|nextColumns)\b/.test(priv[0].text));
 q("normalized reflected quotient exact",neu.includes("have highOuter : 1 = (p 0 + carry p (L - 1)) / 10 := by\n      simpa only [Nat.sub_zero, growing] using transition0.2"));
 q("same-word head-helper arguments",neu.includes("growing_head_two_scalar (p 0) (carry p 1) (carry p (L - 1))\n        high1Bound highOuter outerLaw"));
 q("residue helper closes both bit cases",priv[1].text.includes("have cases : H = 0 ∨ H = 1 := by omega")&&priv[1].text.includes("rcases cases with rfl | rfl <;> decide"));
 q("same reflected bit at residue call",neu.includes("eleven_bit_residue_le_two (carry p (L - 1)) high1Bound"));
 const lineSet=t=>t.split("\n").filter(x=>/^(import|open|set_option|namespace|end) /.test(x));
 q("imports/options/namespaces unchanged",eq(lineSet(old),lineSet(neu)));
 q("no resource/trust bypass",!/\b(sorry|admit|native_decide)\b|^axiom |^set_option (maxHeartbeats|maxRecDepth)/m.test(neu));
 q("no actual predecessor or new map chosen",!/\b(canonical_exists|previous_columns|physical_step_of_orbit)\b/.test(neu));
 const examples=[...audit.matchAll(/^example[\s\S]*?(?=\n#check )/gm)].map(x=>x[0]);
 q("three full audit examples",examples.length===3);
 for(let i=0;i<3;i++){
  const api=s.public_interfaces[i],src=header(npub[i].text),ah=examples[i].slice(0,examples[i].indexOf(" := by")),body=examples[i].slice(examples[i].indexOf("  exact ")+8).trim();
  q("complete source/audit full"+api.explicit_inputs,src===api.complete_source_header&&norm(ah)===norm(src.replace("theorem "+api.short_name,"example"))&&eq(binders(src),api.ordered_inputs)&&api.explicit_inputs===[6,7,17][i]);
  q("ordered application/query full"+api.explicit_inputs,norm(body)===norm(api.complete_audit_application)&&audit.includes("#check "+api.name)&&audit.includes("#print axioms "+api.name));
 }
 const ctx=s.complete_source_context;
 q("all five source identities",ctx.length===5&&ctx.every(x=>ident(x.complete_text,x.pin)));
 const imports=t=>[...t.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 q("all import lists exact",ctx.every(x=>eq(imports(x.complete_text),x.direct_imports)));
 const edges=ctx.flatMap(x=>x.direct_imports.filter(y=>y!=="Std").map(y=>[x.module,y]));
 q("unchanged five-node four-edge topology",edges.length===4&&eq(edges,prior.literal_import_graph.project_edges)&&eq(ctx.map(x=>x.module),prior.literal_import_graph.nodes)&&eq(ctx.map(x=>x.module),prior.complete_source_context.map(x=>x.module)));
 q("external Std edge preserved",eq(prior.literal_import_graph.external_edges,[[ctx[0].module,"Std"]])&&eq(ctx[0].direct_imports,["Std"]));
 const reb=v.context_rebases,baseline=prior.complete_source_context,copy=JSON.parse(JSON.stringify(baseline));
 for(const o of reb.operations){const i=Number(o.path.slice(1));if(!eq(copy[i],o.before))throw Error("context before");copy[i]=o.after;}
 q("all three context updates exact",reb.operations.length===3&&eq(copy,ctx));
 for(const o of reb.inverse_operations){const i=Number(o.path.slice(1));if(!eq(copy[i],o.before))throw Error("context inverse before");copy[i]=o.after;}
 q("whole historical context inverse",eq(copy,baseline));
 const br=JSON.stringify(baseline,null,2)+"\n",sr=JSON.stringify(ctx,null,2)+"\n";
 q("context outside hashes",H.bytes(br)===reb.baseline_bytes&&H.sha256(br)===reb.baseline_sha256&&H.bytes(sr)===reb.selected_bytes&&H.sha256(sr)===reb.selected_sha256);
 q("Foundation/Physical records literal",eq(ctx.slice(0,2),baseline.slice(0,2)));
 for(const j of [2,3]){
  const a=decs(baseline[j].complete_text),b=decs(ctx[j].complete_text);
  q("dependency public surface unchanged "+ctx[j].module,eq(a.filter(x=>x.kind==="def"),b.filter(x=>x.kind==="def"))&&eq(a.filter(x=>x.kind==="theorem").map(x=>[x.name,header(x.text)]),b.filter(x=>x.kind==="theorem").map(x=>[x.name,header(x.text)])));
 }
 q("six Foundation headers in selected context",s.called_public_interfaces.length===7&&s.called_public_interfaces.slice(0,6).every(x=>ctx.some(r=>r.pin.blob===x.source.blob&&r.complete_text.includes(x.complete_header))));
 const inherited=s.called_public_interfaces[6],oldIncoming=baseline[3],newIncoming=ctx[3];
 q("seventh historical header provenance exact",inherited.source.blob===oldIncoming.pin.blob&&ident(oldIncoming.complete_text,inherited.source)&&oldIncoming.complete_text.includes(inherited.complete_header));
 q("seventh header literal in selected incoming",oldIncoming.module===newIncoming.module&&newIncoming.complete_text.includes(inherited.complete_header)&&reb.operations.some(o=>o.path==="/3"&&o.before.pin.blob===inherited.source.blob&&o.after.pin.blob===newIncoming.pin.blob));
 const record=s.current_existing_head5_original_record,row=provider.rows[0],rt=JSON.stringify(row,null,2)+"\n";
 q("head5 original row exact identity",H.bytes(rt)===record.original_record_identity.bytes&&H.sha256(rt)===record.original_record_identity.sha256);
 q("head5 original source/object/kind/import joins",row.module===record.module&&row.acceptance_kind===record.acceptance_kind&&eq(row.source,record.source)&&eq(row.object,record.object)&&eq(row.direct_imports,record.direct_imports)&&ctx[2].pin.sha256===row.source.sha256&&ctx[2].pin.bytes===row.source.bytes);
 q("current incoming selected source and audit",eq(ctx[3].pin,s.current_incoming_source_record.source)&&ident(s.current_incoming_source_record.audit.complete_text,s.current_incoming_source_record.audit.pin));
 q("historical PI48 exact reviewed basis",historicalPeer.subject.blob===s.original_source_contract.pin.blob&&historicalPeer.source.blob===s.baseline.pin.blob&&historicalPeer.audit.blob===s.unchanged_audit.pin.blob&&historicalPeer.all_checks_pass===true);
 q("current incoming R2 peer exact subject",incomingPeer.subject.blob===s.current_incoming_source_record.author_contract.blob&&incomingPeer.source.blob===ctx[3].pin.blob&&incomingPeer.status==="PASS_SOURCE_REPAIR_ONLY_NATIVE_PENDING");
 q("new source remains independent/native pending",s.independent_review==="PENDING"||s.independent_review?.status==="PENDING");
 return{checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),independently_derived_edges:edges,changed_helper_headers:priv.map(x=>header(x.text)),public_headers:npub.map(x=>header(x.text)),outside:{bytes:H.bytes(outsideOld),sha256:H.sha256(outsideOld)}};
}
