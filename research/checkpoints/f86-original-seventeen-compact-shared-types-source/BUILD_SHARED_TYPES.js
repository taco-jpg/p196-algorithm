
function declarations(text) {
 const ms=[...text.matchAll(/^(private theorem|abbrev|theorem) ([^\s(]+)/gm)];
 return ms.map((m,i)=>({name:m[2],kind:m[1],start:m.index,text:text.slice(m.index,ms[i+1]?.index??text.length)}));
}
function unparenRange(raw) {
 let begin=0,end=raw.length;
 while(begin<end&&/\s/.test(raw[begin]))begin++;
 while(end>begin&&/\s/.test(raw[end-1]))end--;
 while(raw[begin]==="("&&raw[end-1]===")"){
  let depth=0,whole=true;
  for(let i=begin;i<end;i++){depth+=(raw[i]==="(")-(raw[i]===")");if(depth===0&&i<end-1){whole=false;break;}}
  if(!whole)break;begin++;end--;
  while(begin<end&&/\s/.test(raw[begin]))begin++;
  while(end>begin&&/\s/.test(raw[end-1]))end--;
 }
 return {begin,end,inner:raw.slice(begin,end)};
}
function connectiveSplit(raw) {
 const v=unparenRange(raw);
 if(/^(?:∀|∃|fun\b|let\b)/.test(v.inner))return null;
 for(const op of ["↔","→","∨","∧"]){
  let depth=0;
  for(let i=v.begin;i<v.end;i++){
   if("([{".includes(raw[i]))depth++;
   else if(")]}".includes(raw[i]))depth--;
   else if(depth===0&&raw[i]===op)return {prefix:raw.slice(0,v.begin),left:raw.slice(v.begin,i),op,right:raw.slice(i+1,v.end),suffix:raw.slice(v.end)};
  }
 }
 return null;
}
function factorType(raw,tag,parameters,limit) {
 let number=0;const chunks=[],unsplit=[];
 const signature=names=>names.map(n=>"("+n+" : "+parameters.find(p=>p.name===n).type+")").join(" ");
 function expression(text,root=false) {
  if(text.length<=limit)return text;
  const split=connectiveSplit(text);
  if(!split){unsplit.push({characters:text.length,text});return text;}
  const left=expression(split.left),right=expression(split.right);
  const body=split.prefix+left+split.op+right+split.suffix;
  if(root||body.length<=limit)return body;
  const name="SharedType_"+tag+"_"+String(++number).padStart(3,"0");
  const used=parameters.filter(p=>new RegExp("\\b"+p.name+"\\b").test(text)).map(p=>p.name);
  const call="("+name+(used.length?" "+used.join(" "):"")+")";
  const declaration="private abbrev "+name+(used.length?" "+signature(used):"")+" : Prop :=\n"+body.trim()+"\n\n";
  chunks.push({name,parameters:used,call,original:text,body,declaration});
  return call;
 }
 const factored=expression(raw,true);
 let expanded=factored;
 for(const c of [...chunks].reverse()){
  if(expanded.split(c.call).length<2)throw Error("Missing expansion "+c.name);
  expanded=expanded.split(c.call).join(c.body);
 }
 if(expanded!==raw)throw Error("Exact type expansion differs "+tag);
 return {factored,chunks,unsplit,expanded};
}


function norm(s){return s.replace(/\s+/g," ").trim();}
function outer(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length;i++){d+=(s[i]==="(")-(s[i]===")");if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function split(s,sep){let d=0,start=0,a=[];for(let i=0;i<s.length;i++){d+="([{".includes(s[i])-")]}".includes(s[i]);if(d===0&&s[i]===sep){a.push(s.slice(start,i).trim());start=i+1;}}a.push(s.slice(start).trim());return a;}
function header(text,name){let start=text.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=text.indexOf(" :=",start);if(end<0)throw Error("Missing proof");return text.slice(start,end).trimEnd();}
function parseHeader(text,name){const h=header(text,name),tail=h.slice(("theorem "+name).length);let pos=0,a=[];while(pos<tail.length){while(pos<tail.length&&/\s/.test(tail[pos]))pos++;if(tail[pos]!=="(")break;let start=pos,d=0;do{d+=(tail[pos]==="(")-(tail[pos]===")");pos++;}while(d&&pos<tail.length);const v=tail.slice(start+1,pos-1),k=v.indexOf(":");for(const n of v.slice(0,k).trim().split(/\s+/))a.push([n,v.slice(k+1).trim()]);}return{header:h,args:a,telescope:tail.slice(0,pos),body:tail.slice(pos).trim().slice(1).trim()};}
function canonicalType(s,indexSubstitution=false){
 if(s.trim().startsWith("∀"))s=s.replace(/\b(?:i|j)\b/g,"_bound");
 if(indexSubstitution)s=s.replace(/\bi\b/g,"49");
 s=s.replace(/\bQ\s+U\s+L\b/g,"(nextColumns (nextColumns (nextColumns U L) L) L)").replace(/\bR\s+U\s+L\b/g,"(nextColumns (nextColumns U L) L)").replace(/\bT\s+U\s+L\b/g,"(nextColumns U L)").replace(/\b49\s*\+\s*1\b/g,"50");
 const tok=s.match(/[A-Za-z_][A-Za-z_0-9.]*|[0-9]+|[^\s]/gu)||[];let pos=0;
 function seq(close){const a=[];while(pos<tok.length){const x=tok[pos++];if(x===close)return a.length===1?a[0]:a;if(x==="(")a.push(seq(")"));else a.push(x);}if(close)throw Error("Unbalanced type");return a.length===1?a[0]:a;}return seq(null);
}

function createLiteralDAG(tag,limit=2048){
 let number=0;const chunks=[],unsplit=[],quantifiers=[],memo=new Map();
 function qsplit(raw,ctx){
  const v=unparenRange(raw);if(!/^[∀∃]/.test(v.inner))return null;
  let depth=0,comma=-1;
  for(let i=v.begin;i<v.end;i++){if(raw[i]==="(")depth++;else if(raw[i]===")")depth--;else if(raw[i]===","&&depth===0){comma=i;break;}}
  if(comma<0)throw Error("Quantifier comma missing");
  const header=raw.slice(v.begin,comma+1),bound=[];
  if(/^∀\s+i\s*,$/.test(header))bound.push({name:"i",type:"Nat"});
  else if(/^∃\s+base\s*,$/.test(header))bound.push({name:"base",type:"Nat"});
  else if(/^∃\s+\(a p : Nat → Nat\)\s+\(V W : Nat\),$/.test(header))bound.push({name:"a",type:"Nat → Nat"},{name:"p",type:"Nat → Nat"},{name:"V",type:"Nat"},{name:"W",type:"Nat"});
  else throw Error("Unrecognized literal quantifier "+header);
  if(bound.some(p=>ctx.some(c=>c.name===p.name)))throw Error("Shadowed literal binder "+header);
  return {prefix:raw.slice(0,comma+1),body:raw.slice(comma+1,v.end),suffix:raw.slice(v.end),bound,header};
 }
 function visit(text,ctx,root=false){
  if(text.length<=limit)return text;
  const q=qsplit(text,ctx);let body;
  if(q){quantifiers.push({header:q.header,bound:q.bound});body=q.prefix+visit(q.body,[...ctx,...q.bound])+q.suffix;}
  else{const sp=connectiveSplit(text);if(!sp){unsplit.push({text,characters:text.length});return text;}body=sp.prefix+visit(sp.left,ctx)+sp.op+visit(sp.right,ctx)+sp.suffix;}
  if(root||body.length<=limit)return body;
  const used=ctx.filter(p=>new RegExp("\\b"+p.name+"\\b").test(text));
  const leading=body.match(/^\s*/)[0],trailing=body.match(/\s*$/)[0],central=body.trim();
  const key=JSON.stringify([used,central]);let c=memo.get(key);
  if(!c){
   const name="LiteralShare_"+tag+"_"+String(++number).padStart(3,"0");
   const call="("+name+(used.length?" "+used.map(x=>x.name).join(" "):"")+")";
   const declaration="private abbrev "+name+(used.length?" "+used.map(p=>"("+p.name+" : "+p.type+")").join(" "):"")+" : Prop :=\n"+central+"\n\n";
   c={name,parameters:used,call,body:central,declaration};memo.set(key,c);chunks.push(c);
  }
  return leading+c.call+trailing;
 }
 function expand(text){let out=text;for(const c of [...chunks].reverse())out=out.split(c.call).join(c.body);return out;}
 function factor(raw,parameters){
  if(/\/-|--|"/.test(raw))throw Error("Unexpected comment/string in literal type");
  const start=chunks.length,before=unsplit.length,body=visit(raw,parameters,true);
  if(expand(body)!==raw)throw Error("Literal DAG exact inverse failed");
  return {body,new_chunks:chunks.length-start,unsplit:unsplit.slice(before),original:raw};
 }
 return {factor,expand,chunks,unsplit,quantifiers};
}


function buildSharedTypes(original,proposedChanges,consumer,literalBridge,fullAudit,H) {
 const prior=declarations(original),byName=n=>prior.find(x=>x.name===n).text;
 let compact=original;
 for(const c of proposedChanges.changes.slice(0,2)){
  const old=byName(c.declaration);
  if(old.split(c.old).length!==2)throw Error("Nonunique prescribed factor");
  compact=compact.replace(old,old.replace(c.old,c.replacement));
 }
 const fw=proposedChanges.changes[2].complete_declaration;
 compact=compact.replace(fw,"");
 const p=declarations(compact).find(x=>x.name==="ParentWitness").text;
 compact=compact.replace(p,fw+p);
 const types=[{name:"LegacyNineResult",params:[["A","Nat → Nat"],["P","Nat → Nat"],["U","Nat → Nat"],["V","Nat"],["W","Nat"],["L","Nat"]]},
 {name:"FullNineResult",params:[["A","Nat → Nat"],["P","Nat → Nat"],["U","Nat → Nat"],["V","Nat"],["W","Nat"],["L","Nat"]]},
 {name:"FullFourteenResult",params:[["A","Nat → Nat"],["P","Nat → Nat"],["U","Nat → Nat"],["V","Nat"],["W","Nat"],["L","Nat"]]},
 {name:"ParentWitness",params:[["t","Nat"],["d","Nat → Nat"],["a","Nat → Nat"],["p","Nat → Nat"],["L","Nat"],["V","Nat"],["W","Nat"]]}];
 const groups=[];
 for(const t of types){
  const old=declarations(compact).find(x=>x.name===t.name).text,k=old.indexOf(": Prop :=");
  const head=old.slice(0,k+9),rhs=old.slice(k+9),result=factorType(rhs,t.name,t.params.map(([name,type])=>({name,type})),2048);
  const replacement=result.chunks.map(x=>x.declaration).join("")+head+result.factored;
  compact=compact.replace(old,replacement);
  groups.push({name:t.name,original_declaration:old,replacement_declaration:replacement,header:head,original_rhs:rhs,
    factored_rhs:result.factored,chunks:result.chunks,unsplit:result.unsplit});
 }
 let recovered=compact;
 for(const g of [...groups].reverse()){
  if(recovered.split(g.replacement_declaration).length!==2)throw Error("Nonunique group inverse");
  recovered=recovered.replace(g.replacement_declaration,g.original_declaration);
 }
 recovered=recovered.replace(fw,"");
 const rp=declarations(recovered).find(x=>x.name==="ParentWitness").text;
 recovered=recovered.replace(rp,rp+fw);
 for(const c of proposedChanges.changes.slice(0,2)){const old=declarations(recovered).find(x=>x.name===c.declaration).text;recovered=recovered.replace(old,old.replace(c.replacement,c.old));}
 if(recovered!==original)throw Error("Full source inverse failed");
 const opens=original.split("\n").filter(l=>l.startsWith("open ")).join("\n");
 const options=original.split("\n").filter(l=>l.startsWith("set_option ")).join("\n");
 let audit="import Original17CheckedExitWitnessPorts\n\nnamespace P196.Research.Original17CheckedExitTypeSharingAudit\n"+opens+"\nopen P196.Research.Original17CheckedExitWitnessPorts\n"+options+"\n\n";
 const interfaces=[];
 for(const t of types){
  const old=byName(t.name),k=old.indexOf(": Prop :="),parameters=old.slice(("abbrev "+t.name).length,k).trim();
  const rhs=old.slice(k+9).trim(),name="literal_"+t.name;
  const header="theorem "+name+" "+parameters+" :\n    "+t.name+" "+t.params.map(p=>p[0]).join(" ")+" ↔\n"+rhs;
  audit+=header+" := Iff.rfl\n\n";interfaces.push({name,header,proof:"Iff.rfl",source_rhs_identity:H.fingerprint(rhs)});
 }
 for(const x of interfaces)audit+="#print axioms "+x.name+"\n";
 audit+="end P196.Research.Original17CheckedExitTypeSharingAudit\n";
 const records=[],check=(name,pass,detail)=>records.push({name,passed:pass,detail});
 check("whole_source_inverse",recovered===original,H.fingerprint(recovered));
 for(const old of prior.filter(d=>d.kind.includes("theorem"))){
  const start=compact.indexOf(old.text);
  check("unchanged_proof:"+old.name,start>=0,H.fingerprint(old.text));
 }
 for(const group of groups){
  check("same_binder_header:"+group.name,group.replacement_declaration.endsWith(group.header+group.factored_rhs),H.fingerprint(group.header));
  let expand=group.factored_rhs;
  for(const chunk of [...group.chunks].reverse())expand=expand.split(chunk.call).join(chunk.body);
  check("exact_rhs_expansion:"+group.name,expand===group.original_rhs,H.fingerprint(expand));
 }
 check("original17_source_untouched",H.fingerprint(consumer).sha256==="0daf02cac4f35fefe9a44f0a3fb60df585b15990fcad7be7e6d7cd9ae9dd0a48",H.fingerprint(consumer));
 check("witness_literal_bridge_untouched",H.fingerprint(literalBridge).sha256==="49a02a048f6cceb5584d8da4a7b78ab48387cbe3edc0e3558968b86aac7f6b6b",H.fingerprint(literalBridge));
 check("original17_literal_audit_untouched",H.fingerprint(fullAudit).sha256==="213e0f79b3880d7199333992fd7c23067f4331adf69dbaefc69e1a9cec8f1190",H.fingerprint(fullAudit));
 check("four_complete_Iff_rfl",interfaces.length===4&&audit.split(" := Iff.rfl").length===5,interfaces.map(x=>x.name));
 const metadata={schema:1,status:"SOURCE_ONLY_UNCOMPILED",original:H.fingerprint(original),current:H.fingerprint(compact),sharing_audit:H.fingerprint(audit),
  original_candidate:"e252c346652c4aba23de979da54ba6b0e04a3c6e",types:groups.map(g=>({name:g.name,chunks:g.chunks.length,max_chunk_characters:Math.max(0,...g.chunks.map(c=>c.body.length)),unsplit:g.unsplit.map(x=>({characters:x.characters,identity:H.fingerprint(x.text)}))})),
  original_public_binders:17,original_public_premises:14,original_conclusion_guards:5,proof_body_edits:0,original17_source_edits_by_core_transform:0,literal_audit_edits_by_core_transform:0,new_caller_premises:0,complete_inverse:true,native_executions:0,performance:"UNMEASURED"};
 return {source:compact,audit,groups,interfaces,records,metadata};
}


function buildAuditAndConsumerProposals(files,E,H){
 const cp=Object.keys(files).find(x=>x.startsWith("draft/Outer"));
 const oldConsumer=files[cp],oldWitness=files["draft/Original17CheckedExitWitnessPortsLiteralBridge.lean"],oldFull=files["draft/FullTypeAudit.lean.txt"];
 const p7=E.packed.args.map(([name,type])=>({name,type})),p3=E.full.args.map(([name,type])=>({name,type}));
 const operations=[],checks=[];
 const check=(name,passed,detail)=>{checks.push({name,passed,detail});if(!passed)throw Error(name);};
 const one=(text,old,now)=>{if(text.split(old).length!==2)throw Error("Nonunique operation");return text.replace(old,now);};
 const qs=text=>text.split("\n").filter(l=>l.startsWith("#print axioms "));
 const dcon=createLiteralDAG("Original151",2048);
 const originalDecl=declarations(oldConsumer).find(x=>x.name==="Original151Conclusion").text;
 const colon=originalDecl.indexOf(": Prop :="),head=originalDecl.slice(0,colon+9),raw=originalDecl.slice(colon+9);
 const fcon=dcon.factor(raw,p3),replacement=dcon.chunks.map(x=>x.declaration).join("")+head+fcon.body;
 const consumer=one(oldConsumer,originalDecl,replacement);
 operations.push({kind:"consumer_type_only",file:cp,before:originalDecl,after:replacement});
 check("consumer_whole_inverse",one(consumer,replacement,originalDecl)===oldConsumer,H.fingerprint(oldConsumer));
 for(const d of declarations(oldConsumer).filter(x=>x.name!=="Original151Conclusion"))
  check("consumer_declaration_exact:"+d.name,consumer.includes(d.text),H.fingerprint(d.text));
 check("consumer_complete_literal_expansion",dcon.expand(fcon.body)===raw,H.fingerprint(raw));

 const dw=createLiteralDAG("WitnessAudit",2048);
 const literalRoots=[];
 const root=(name,raw,params)=>{
  const fact=dw.factor(raw,params),call="("+name+" "+params.map(p=>p.name).join(" ")+")";
  const declaration="private abbrev "+name+" "+params.map(p=>"("+p.name+" : "+p.type+")").join(" ")+" : Prop :=\n"+fact.body+"\n\n";
  const x={name,raw,params,call,body:fact.body,declaration};literalRoots.push(x);return x;
 };
 const wPacked=root("LiteralPackedWitness",E.packedR,p7),wExtended=root("LiteralExtendedWitness",E.extendedR,p7);
 const parentRaw=E.same.args.find(a=>a[0]==="hParent")[1];
 const wParent=root("LiteralParentWitness",parentRaw,p7);
 let witness=oldWitness;
 for(const [item,r] of [[E.packed,wPacked],[E.extended,wExtended]]){
  const now=one(item.header,r.raw,r.call);witness=one(witness,item.header,now);
  operations.push({kind:"witness_literal_header",file:"draft/Original17CheckedExitWitnessPortsLiteralBridge.lean",before:item.header,after:now});
 }
 let sameHeader=E.same.header;
 const tel=one(E.same.telescope,parentRaw,wParent.call);
 sameHeader=one(sameHeader,E.same.telescope,tel);
 sameHeader=one(sameHeader,E.same.body,wExtended.call);
 witness=one(witness,E.same.header,sameHeader);
 operations.push({kind:"witness_same_header",file:"draft/Original17CheckedExitWitnessPortsLiteralBridge.lean",before:E.same.header,after:sameHeader});
 const defs=dw.chunks.map(c=>c.declaration).join("")+literalRoots.map(x=>x.declaration).join("");
 const anchor="theorem packed_witness_exact_iff";
 witness=one(witness,anchor,defs+anchor);
 operations.push({kind:"witness_literal_definitions",file:"draft/Original17CheckedExitWitnessPortsLiteralBridge.lean",before:anchor,after:defs+anchor});
 let wi=witness;for(const op of [...operations].reverse().filter(o=>o.file==="draft/Original17CheckedExitWitnessPortsLiteralBridge.lean"))wi=one(wi,op.after,op.before);
 check("witness_whole_inverse",wi===oldWitness,H.fingerprint(wi));
 check("witness_all_original_axiom_queries",JSON.stringify(qs(witness))===JSON.stringify(qs(oldWitness)),qs(witness));
 for(const x of literalRoots)check("witness_root_expansion:"+x.name,dw.expand(x.body)===x.raw,H.fingerprint(x.raw));

 const df=createLiteralDAG("FullAudit",2048),ff=df.factor(E.fullR,p3);
 const rootName="LiteralFullConclusion",rootCall="("+rootName+" t d L)";
 const fullDecl="private abbrev "+rootName+" (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n"+ff.body+"\n\n";
 const fullDefs=df.chunks.map(c=>c.declaration).join("")+fullDecl;
 check("full_literal_exactly_two_occurrences",oldFull.split(E.fullR).length===3,H.fingerprint(E.fullR));
 let full=oldFull.split(E.fullR).join(rootCall);
 full=one(full,"theorem full_quantified_exact_iff",fullDefs+"theorem full_quantified_exact_iff");
 operations.push({kind:"full_audit_literal_replace_two",file:"draft/FullTypeAudit.lean.txt",before:E.fullR,after:rootCall,occurrences:2});
 operations.push({kind:"full_audit_literal_definitions",file:"draft/FullTypeAudit.lean.txt",before:"theorem full_quantified_exact_iff",after:fullDefs+"theorem full_quantified_exact_iff"});
 const fi=one(full,fullDefs+"theorem full_quantified_exact_iff","theorem full_quantified_exact_iff").split(rootCall).join(E.fullR);
 check("full_audit_whole_inverse",fi===oldFull,H.fingerprint(fi));
 check("full_audit_complete_literal_expansion",df.expand(ff.body)===E.fullR,H.fingerprint(E.fullR));
 check("full_audit_original_axiom_queries",JSON.stringify(qs(full))===JSON.stringify(qs(oldFull)),qs(full));
 check("full_audit_original17_telescope",full.includes(E.example.telescope),H.fingerprint(E.example.telescope));
 check("full_audit_five_guard_order",full.replace(/\s+/g," ").includes(E.exampleParts.slice(0,5).join(" → ").replace(/\s+/g," ")),E.exampleParts.slice(0,5));
 const stat=(d,body)=>({chunks:d.chunks.length,max_body_characters:Math.max(0,...d.chunks.map(x=>x.body.length),body.length),unsplit:d.unsplit.map(x=>({characters:x.characters,identity:H.fingerprint(x.text)})),quantifier_contexts:d.quantifiers.length});
 return {consumer,witness,full,operations,checks,consumerDag:{chunks:dcon.chunks,root:fcon},witnessDag:{chunks:dw.chunks,roots:literalRoots},fullDag:{chunks:df.chunks,root:{name:rootName,call:rootCall,body:ff.body,raw:E.fullR,declaration:fullDecl}},
 metadata:{status:"SOURCE_ONLY_AUDIT_RESTRUCTURING_PROPOSAL",consumer:{before:H.fingerprint(oldConsumer),after:H.fingerprint(consumer),...stat(dcon,fcon.body)},witness:{before:H.fingerprint(oldWitness),after:H.fingerprint(witness),...stat(dw,"")},full:{before:H.fingerprint(oldFull),after:H.fingerprint(full),...stat(df,ff.body)},new_native_executions:0,source_proof_edits:0,original17_binders:17,original_premises:14,returned_guards:5,performance:"UNMEASURED",opaque_literal_definitions:0,literal_expansions_exact:true}};
}


function buildCurrentSharedPacket(inputs,H){
 const coreName="draft/Original17CheckedExitWitnessPorts.lean",witnessName="draft/Original17CheckedExitWitnessPortsLiteralBridge.lean",auditName="draft/FullTypeAudit.lean.txt";
 const files={};for(const [p,t]of Object.entries(inputs))if(p.startsWith("reference/e252/"))files[p.slice("reference/e252/".length)]=t;
 const consumerName=Object.keys(files).find(p=>p.startsWith("draft/Outer"));
 const selectors=JSON.parse(inputs["TYPE_SHARING_SELECTORS.json"]),decls=declarations(files[coreName]);
 const changes=selectors.operations.slice(0,2).map(x=>{
  const d=decls.find(d=>d.name===x.declaration).text,old=d.slice(x.start_character,x.start_character+x.length_characters);
  if(H.fingerprint(old).sha256!==x.preimage.sha256||d.split(old).length!==2)throw Error("Selector preimage "+x.id);
  return {...x,old};
 });
 const fw=decls.find(d=>d.name==="Forward26Witness").text;
 if(H.fingerprint(fw).sha256!==selectors.operations[2].complete_declaration.sha256)throw Error("Forward declaration preimage");
 changes.push({id:selectors.operations[2].id,complete_declaration:fw,body_unchanged:true});
 const E={packed:parseHeader(files[witnessName],"packed_witness_exact_iff"),extended:parseHeader(files[witnessName],"extended_witness_exact_iff"),same:parseHeader(files[witnessName],"same_parent_witness_extension_literal"),full:parseHeader(files[auditName],"full_quantified_exact_iff"),example:parseHeader(files[auditName].replace(/^example\b/m,"theorem original_example"),"original_example")};
 for(const k of ["packed","extended","full"])E[k+"R"]=split(outer(E[k].body),"↔")[1];E.exampleParts=split(E.example.body,"→");
 const C=buildSharedTypes(files[coreName],{changes},files[consumerName],files[witnessName],files[auditName],H);
 const A=buildAuditAndConsumerProposals(files,E,H);
 return {core:C,audits:A,expressions:E,generated:{
  [coreName]:C.source,
  [consumerName]:A.consumer,
  "audit_proposal/Original17CheckedExitWitnessPortsLiteralBridge.lean":A.witness,
  "audit_proposal/FullTypeAudit.lean.txt":A.full,
  "audit_proposal/Original17CheckedExitWitnessPortsTypeSharingAudit.lean":C.audit
 }};
}
