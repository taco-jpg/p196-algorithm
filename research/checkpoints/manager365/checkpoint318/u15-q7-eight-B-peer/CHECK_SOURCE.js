
function check403(I,H,E,R,X,F) {
 const checks=[];
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),...(JSON.stringify(a)===JSON.stringify(b)?{}:{expected:b,actual:a})});
 const yes=(id,b)=>checks.push({id,pass:!!b});
 const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const parse=b=>{const p=R.topBoundary(b,"assign"),h=b.slice(7,p).trim(),c=R.topBoundary(h,"colon");return{binders:h.slice(0,c).trim(),type:h.slice(c+1).trim(),args:E.binderArgs(h.slice(0,c).trim()),proof:b.slice(p+2).trim().replace(/^by\s*/,"")}};
 const audit=s=>{const blocks=X(s),queries=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());const records=blocks.map(parse);return{blocks,queries,records,counts:[blocks.length,records.reduce((z,r)=>z+r.args.length,0),records.filter(r=>/^(?:exact (?:Iff\.rfl|rfl)$|funext\b|constructor\b)/.test(r.proof)).length]};};
 const apply=(s,ops,rev=false)=>{for(const o of rev?[...ops].reverse():ops){const old=rev?o.after:o.before,ne=rev?o.before:o.after;if(s.slice(o.offset,o.offset+old.length)!==old)throw Error("inverse mismatch at "+o.offset);s=s.slice(0,o.offset)+ne+s.slice(o.offset+old.length);}return s;};
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),C=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
 eq("selected source",H.ident(I.SOURCE),A.selected_source);
 eq("complete identity in receipt",H.ident(I.AUTHOR_COMPLETE),receipt.complete);
 eq("member count",C.members.length,15);eq("receipt member count",receipt.member_count,15);
 C.members.forEach((m,i)=>{eq("member body identity "+m.path,H.ident(m.body),m.identity);eq("member standalone whole read "+m.path,I.MEMBER_READBACKS[i].body,m.body);eq("receipt member identity "+m.path,receipt.member_rehashes[i].identity,m.identity);yes("receipt member matched "+m.path,receipt.member_rehashes[i].matched===true);});
 eq("public embedded same",I.PUBLIC,C.members[1].body);eq("full embedded same",I.FULL,C.members[2].body);eq("source embedded same",I.SOURCE,C.members[0].body);eq("API embedded same",I.API,C.members[3].body);eq("inverse embedded same",I.INVERSE,C.members[4].body);eq("supply embedded same",I.SUPPLY,C.members[6].body);
 const pub=audit(I.PUBLIC),full=audit(I.FULL),prior=audit(I.DD9_FULL);
 eq("public full inventory",pub.counts,[2,15,1]);eq("full inventory",full.counts,[239,1851,131]);eq("inherited inventory",prior.counts,[237,1836,130]);eq("public query count",pub.queries.length,2);eq("full query count",full.queries.length,239);
 eq("metadata inventory",[A.inventory.public_examples,A.inventory.public_arguments,A.inventory.new_predicate_bodies,A.inventory.combined_examples,A.inventory.combined_arguments,A.inventory.combined_predicate_bodies],[2,15,1,239,1851,131]);
 prior.blocks.forEach((b,i)=>{eq("inherited full assertion "+(i+1),full.blocks[i],b);eq("inherited axiom query "+(i+1),full.queries[i],prior.queries[i]);});
 pub.blocks.forEach((b,i)=>{eq("appended full assertion "+(i+1),full.blocks[237+i],b);eq("appended full query "+(i+1),full.queries[237+i],pub.queries[i]);});
 const ds=A.public.map(d=>E.apiDecl(I.SOURCE,d.name,A.selected_source.git_blob));
 A.public.forEach((m,i)=>{const d=ds[i];for(const k of ["name","kind","qualified","namespace","header","binders","args","arity","type","opens","body"])eq("public "+d.name+" "+k,d[k],m[k]);eq("public "+d.name+" full declaration",d.declaration,m.full_declaration);eq("public "+d.name+" full assertion",E.publicExample(d),pub.blocks[i]);eq("public "+d.name+" query",d.qualified,pub.queries[i]);});
 const names=[...I.SOURCE.matchAll(/^(?:def|theorem) (\S+)/gm)].map(m=>m[1]);eq("all public names",names,A.public.map(d=>d.name));
 A.private_helpers.forEach(m=>{const d=E.apiDecl(I.SOURCE,m.name,A.selected_source.git_blob);for(const k of ["header","binders","args","arity","type","body","declaration"])eq("private "+d.name+" "+k,d[k],m[k]);});
 for(const n of ["Cell","actual_ng_cell"]){const x=E.apiDecl(I.SOURCE,n,"candidate"),y=E.apiDecl(I.PORTS,n,"donor");eq("literal donor "+n+" header",x.header,y.header);eq("literal donor "+n+" body",x.body,y.body);}
 eq("addition count",V.additions.length,2);
 V.additions.forEach((v,i)=>{const body=i===0?I.SOURCE:I.PUBLIC;eq("addition before "+i,H.ident(""),v.before);eq("addition after "+i,H.ident(body),v.after);eq("addition forward "+i,apply("",[v.operation]),body);eq("addition reverse "+i,apply(body,[v.operation],true),"");});
 eq("full inverse predecessor",H.ident(I.DD9_FULL),V.full_audit.before);eq("full inverse successor",H.ident(I.FULL),V.full_audit.after);eq("full forward",apply(I.DD9_FULL,V.full_audit.operations),I.FULL);eq("full reverse",apply(I.FULL,V.full_audit.operations,true),I.DD9_FULL);
 eq("parent preserved",H.ident(I.DD9_SOURCE),V.preserved.source_parent);eq("actual parent preserved",H.ident(I.ACTUAL_PARENT),V.preserved.actual_parent);eq("incoming preserved",H.ident(I.INCOMING),V.preserved.incoming_owner);eq("old files edited",V.preserved.old_files_edited,0);
 const owners={};for(const n of ["SOURCE","DD9_SOURCE","ACTUAL_PARENT","INCOMING","STEP","PORTS","SYSTEM","FOUNDATION"])owners[H.ident(I[n]).git_blob]=I[n];
 const imported=[];
 A.used_imported_contracts.forEach(m=>{
   const i=m.full_example_index_1-1,r=full.records[i];eq("imported "+m.query+" query",full.queries[i],m.query);
   for(const k of ["binders","args","type","proof"])eq("imported "+m.query+" "+k,r[k],m[k]);
   if(m.source_owner){const owner=owners[m.source_owner];yes("owner held "+m.query,typeof owner==="string");const d=E.apiDecl(owner,m.query.split(".").at(-1),m.source_owner);eq("owner complete assertion "+m.query,norm(E.publicExample(d)),norm(full.blocks[i]));imported.push({name:m.query,owner:m.source_owner,declaration:d.declaration,audit:full.blocks[i]});}
 });
 const O={entry:E.apiDecl(I.SYSTEM,"EightEntryPorts","system").body,system:E.apiDecl(I.SYSTEM,"EightEntrySystem","system").body,incoming:E.apiDecl(I.INCOMING,"EightAcceptedIncoming","incoming").body,accepted:E.apiDecl(I.INCOMING,"eight_entry_accepted_high_fifth","incoming").type,upstream:E.apiDecl(I.DD9_SOURCE,"EightEightUpstreamData","parent").body};
 A.context_destructures.forEach(m=>{const fs=F.rightSpineFields(O[m.name],R.maskLeanPreservingLength).map(x=>({kind:x.kind==="exists"?"witness":"fact",text:x.kind==="exists"?x.name:x.text}));eq("full ordered fields "+m.name,fs,m.fields);});
 const tupleSpecs=[
 ["system","rcases systemCopy with",["_aa","_ar","_au","_av"]],
 ["entry","rcases entry with",["ql5"]],
 ["incoming","rcases incomingCopy with",["ab","terminal","mapB"]],
 ["accepted","rcases accepted with",["bl4","bb4","a49"]],
 ["upstream","rcases dataCopy with",["a63","a79","a810"]]
 ];
 const tupleBindings=[];
 tupleSpecs.forEach(([name,marker,used])=>{const tokens=F.proofTupleNames(ds[1].body,marker),fields=A.context_destructures.find(x=>x.name===name).fields;eq("destructure arity "+name,tokens.length,fields.length);tupleBindings.push({name,tokens,fields});});
 const tb=n=>tupleBindings.find(x=>x.name===n);
 for(const [context,index,name,text]of[
 ["system",1,"room","8 < L"],["entry",10,"ql5","carry q 5 = 0"],
 ["incoming",1,"ab","Admissible L b"],["incoming",2,"terminal","carry b L = 0"],
 ["incoming",3,"mapB","(∀ i, i < L → nextColumns b L i = a i)"],
 ["accepted",4,"bl4","carry b 4 = 1"],["accepted",5,"bb4","carry b (L - 4) = 0"],["accepted",6,"a49","a 4 = 9"],
 ["upstream",11,"a63","a 6 = 3"],["upstream",12,"a79","a 7 = 9"],["upstream",19,"a810","a 8 = 10"]
 ]){eq("exact field token "+name,tb(context).tokens[index-1],name);eq("exact field proposition "+name,norm(tb(context).fields[index-1].text),norm(text));}
 const ports=E.apiDecl(I.PORTS,"EightFifteenEightPorts","ports");eq("a5 existing ports field",F.rightSpineFields(ports.body,R.maskLeanPreservingLength)[2].text,"a 5 = 16");
 const phase=E.apiDecl(I.ACTUAL_PARENT,"TenEightAllLowReturnPhaseAt","parent"),endpoint=E.apiDecl(I.ACTUAL_PARENT,"retain_same_ten_eight_all_low_return","parent");
 eq("full91 phase body",S.phase.full_body,phase.body);eq("phase owner",S.phase.source,H.ident(I.ACTUAL_PARENT));const pf=F.rightSpineFields(phase.body,R.maskLeanPreservingLength);eq("phase91 count",pf.length,91);
 S.phase.relevant_fields.forEach(m=>{const f=pf[m.index-1];eq("supply field kind "+m.index,m.kind,f.kind==="exists"?"witness":"fact");eq("supply field text "+m.index,m.text,f.kind==="exists"?f.name:f.text);});
 for(const k of ["qualified","binders","args","type"])eq("Original9 "+k,S.original_nine[k],endpoint[k]);eq("Original9 full declaration",S.original_nine.declaration,endpoint.declaration);eq("Original9 unchanged",S.original_nine.modified,false);eq("Original9 argument list",endpoint.args,["t","P","d","p","g","ht","old","fourth","start"]);
 eq("actual source exact owner",S.actual_parent,H.ident(I.ACTUAL_PARENT));const step=E.apiDecl(I.STEP,"SameNongrowingFourStep","step");eq("exact SameStep owner",S.actual_earlier_contract.owner,H.ident(I.STEP));eq("exact SameStep declaration",S.actual_earlier_contract.declaration,step.declaration);
 eq("SAME row substitution",S.row_substitution,{a:"columnSum a L",r:"columnSum r M",u:"columnSum u U",v:"columnSum v V",q:"columnSum w W",h:"columnSum d P",p:"p",g:"g",b:"columnSum b K"});
 yes("SAME K=L field",step.body.includes("∧ K = L ∧"));yes("SAME time",step.body.includes("Canonical (orbit 196 (t-1)) e K"));yes("SAME complete map",step.body.includes("(∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i)"));
 const out=F.rightSpineFields(ds[1].type,R.maskLeanPreservingLength),old=ds[1].binders.slice(ds[1].binders.indexOf("(old :")+6).trim().slice(0,-1).trim();
 eq("whole supplied old first",norm(out[0].text.slice(1,-1)),norm(old));
 eq("exact additional guard",norm(out[1].text),norm("(q 7 = 8 → EightEightUpstreamData L W P a r u v q h p g ∧ EightEightPredecessorCases L b)"));
 yes("exact parent proof retention",ds[1].body.startsWith("by\n  refine ⟨old, ?_⟩"));yes("one existing accepted theorem call",(ds[1].body.match(/\beight_entry_accepted_high_fifth\b/g)||[]).length===1);
 yes("no predecessor call",!/\bprevious_columns\b|\bobtain\s+⟨[a-z],/.test(ds[1].body));
 eq("project import",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenEightEightUpstreamPorts"]);
 eq("options",[...I.SOURCE.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false"]);
 yes("no admission token in new code",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(R.maskLeanPreservingLength(I.SOURCE).replace(/^#print axioms.*$/gm,"")));
 const parentPeer=JSON.parse(I.DD9_PEER),parentReceipt=JSON.parse(I.DD9_PEER_RECEIPT),parentComplete=JSON.parse(I.DD9_PEER_COMPLETE);
 eq("exact parent peer source",parentPeer.source,H.ident(I.DD9_SOURCE));eq("exact parent peer audit",parentPeer.full_audit,H.ident(I.DD9_FULL).git_blob);eq("parent peer status",parentPeer.status,"PASS_SOURCE_API_ONLY_UNCOMPILED");eq("parent peer complete read",parentReceipt.complete,H.ident(I.DD9_PEER_COMPLETE));
 parentComplete.records.forEach(m=>eq("parent peer member "+m.path,H.ident(m.body),m.identity));
 const result={schema:"p196.392.q78-Ba.independent-checks.v1",status:"SOURCE_DATA_ONLY",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
 return {result,source_declarations:ds,imported_owner_spans:imported,tuple_bindings:tupleBindings,original91_fields:pf};
}
