function extractDecl(src,name){const re=/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm;const all=[...src.matchAll(re)],i=all.findIndex(m=>m[1]===name);if(i<0)throw Error("missing "+name);let out=src.slice(all[i].index,i+1<all.length?all[i+1].index:src.indexOf("\nend ",all[i].index));out=out.replace(/\n\/--(?:(?!\/--)[\s\S])*?-\/\s*$/,"\n");return out.trimEnd()+"\n\n";}
function explicitHeaderArguments(raw){
 let i=0,out=[];
 while(i<raw.length){
  while(/\s/.test(raw[i]??"")&&i<raw.length)i++;
  if(raw[i]===":")break;
  const open=raw[i],close=open==="("?")":open==="{"?"}":null;
  if(!close)throw Error("Unexpected theorem binder "+raw.slice(i,i+30));
  const start=++i;let depth=1;
  while(i<raw.length&&depth){if(raw[i]===open)depth++;if(raw[i]===close)depth--;i++;}
  if(depth)throw Error("Unclosed theorem binder");
  const block=raw.slice(start,i-1),colon=block.indexOf(":");if(colon<0)throw Error("Untyped theorem binder");
  if(open==="(")out.push(...block.slice(0,colon).trim().split(/\s+/));
 }
 return out;
}
function buildInventoryNode(spec,H){
 const S=spec.source_text,A=spec.audit_text,P=spec.api_text?JSON.parse(spec.api_text):null,G=spec.review_text?JSON.parse(spec.review_text):null;
 const module=(S.match(/^namespace ([^\n]+)/m)||[])[1];if(!module||module!==spec.module)throw Error("module "+spec.module);
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const lookup=(o,k,fq,i)=>Array.isArray(o?.[k])?o[k][i]:o?.[k]?.[fq];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},args={},counts={};
 const pubs=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)],audits=[...A.matchAll(/^example([\s\S]*?):=/gm)];
 add("public/audit endpoint count",pubs.length===audits.length&&pubs.length>0);
 for(let j=0;j<pubs.length;j++){
  const m=pubs[j],fq=module+"."+m[1],start=m.index+m[0].length,proof=S.indexOf(":= by",start);
  if(proof<0)throw Error("source proof delimiter "+fq);
  const raw=S.slice(start,proof),ar=audits[j]?.[1];
  rawPublic[fq]=raw;rawExpanded[fq]=ar;fullPublic[fq]=raw.trim();fullExpanded[fq]=ar?.trim();
  add(fq+" complete source/audit type",raw===ar);
  const provider=lookup(P,"argument_order",fq,j)?P:lookup(G,"argument_order",fq,j)?G:null;
  if(!provider)throw Error("caller authority "+fq);
  const ao=lookup(provider,"argument_order",fq,j);args[fq]=typeof ao==="string"?ao.trim().split(/\s+/):ao;counts[fq]=lookup(provider,"explicit_argument_counts",fq,j);
  add(fq+" complete caller count",Array.isArray(args[fq])&&args[fq].length===counts[fq]);
  const sourceArgs=explicitHeaderArguments(raw);
  add(fq+" exact source explicit arguments",JSON.stringify(sourceArgs)===JSON.stringify(args[fq]));
  const auditEnd=audits[j].index+audits[j][0].length,nextAudit=audits[j+1]?.index??A.length;
  const auditApplication=A.slice(auditEnd,nextAudit).trim().split(/\n\s*\n|^\s*#|^end\b/m)[0].trim().replace(/^by\s+exact\s+/,"").replace(/\s+/g," ");
  add(fq+" actual complete audit application",auditApplication===fq+" "+args[fq].join(" "));

  const maps=lookup(G,"raw_public_types",fq,j)?G:lookup(P,"raw_public_types",fq,j)?P:null;
  if(maps){add(fq+" supplied raw public map",lookup(maps,"raw_public_types",fq,j)===raw);add(fq+" supplied raw expanded map",lookup(maps,"raw_expanded_types",fq,j)===ar);add(fq+" supplied full maps",lookup(maps,"full_public_types",fq,j).trim()===raw.trim()&&lookup(maps,"full_expanded_types",fq,j).trim()===ar.trim());}
 }
 const sh=H(S),ah=H(A);
 for(const [kind,hash,origin]of[["source",sh,spec.source],["audit",ah,spec.audit]])add(kind+" complete expected pin",(!origin.bytes||origin.bytes===hash.bytes)&&(!origin.git_blob||origin.git_blob===hash.git_blob)&&(!origin.sha256||origin.sha256===hash.sha256));
 add("source cannot bypass proof",!(/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(S)));
 if(G){add("held review standard source-only status",G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false);add("held review binds current source",G.source.git_blob===sh.git_blob&&G.source.sha256===sh.sha256);add("held review binds current audit",G.audit.git_blob===ah.git_blob&&G.audit.sha256===ah.sha256);}
 const direct_imports=S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 const review=G?{...spec.review,hash:H(spec.review_text),schema:G.schema,status:G.status,checks_passed:G.checks_passed,checks_failed:G.checks_failed,findings:G.findings_count??G.mathematical_findings_count??G.mathematical_findings?.length??null,full_module_scope:true,native_acceptance:false,review_reexecuted_here:false}:null;
 return{node:{module,task:spec.task??null,role:spec.role??"TRANSITIVE_UNACCEPTED_IMPORT",source:{...spec.source,...sh},audit:{...spec.audit,...ah},api_document:spec.api?{...spec.api,hash:H(spec.api_text)}:null,author_final:spec.author_final??null,source_status:"SOURCE_ONLY_UNCOMPILED",native_acceptance:false,direct_imports,endpoints:Object.keys(rawPublic),full_type_count:pubs.length,explicit_imported_types:audits.length,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,full_public_types:fullPublic,full_expanded_types:fullExpanded,argument_order:args,explicit_argument_counts:counts,raw_public_type_pins:Object.fromEntries(Object.entries(rawPublic).map(([k,v])=>[k,H(v)])),review,review_gap:review?null:(spec.review_gap??"No held whole-module genuine source/API review"),limitations:spec.limitations??[]},checks};
}


function checkReview(input,H) {
  const checks=[], add=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const R=input.references, S=R.source.content, A=R.audit.content;
  const api=JSON.parse(R.api.content), provenance=JSON.parse(R.provenance.content);
  const status=JSON.parse(R.status.content), union=JSON.parse(R.accepted_union.content);
  const unique=new Map();
  for(const r of Object.values(R)) {
    const key=r.ref+":"+r.path;
    if(unique.has(key)) add("duplicate reference role is literal: "+key,unique.get(key).content===r.content&&samePin(unique.get(key).hash,r.hash));
    else unique.set(key,r);
  }
  for(const [key,r] of unique) add("whole ordinary input: "+key,r.complete===true&&typeof r.content==="string"&&samePin(H(r.content),r.hash));
  add("actual subject origins",R.source.ref===input.reviewed_commit&&R.audit.ref===input.reviewed_commit&&R.source_origin.content===S&&R.audit_origin.content===A);
  add("actual author lineage",input.author_binding.commit.sha===input.author_final&&eq(input.author_binding.commit.parents.map(x=>x.sha),[input.reviewed_commit]));
  const roles={source:"sources/TenFourSevenNineReturnFrontier.lean.txt",audit:"sources/ImportedAudit.lean.txt",api:"API_BINDINGS.json",provenance:"PROVENANCE.json",status:"SOURCE_STATUS.json",research:"RESEARCH.md",author_checks:"AUTHOR_CHECKS.json",scalar_evidence:"NEW_SCALAR_EVIDENCE.json",author_checker:"check_source.mjs",receipt:"PUBLICATION_READBACK.json"};
  add("complete current subject tree",input.author_binding.entries.length===10);
  for(const [role,path] of Object.entries(roles)) {
    const e=input.author_binding.entries.find(x=>x.relative_path===path);
    add("actual current subject leaf: "+path,!!e&&e.type==="blob"&&e.sha===R[role].hash.git_blob&&e.size===R[role].hash.bytes);
  }
  const built=buildInventoryNode({module:input.subject,source_text:S,audit_text:A,api_text:R.api.content,source:R.source.hash,audit:R.audit.hash},H);
  checks.push(...built.checks);
  const N=built.node, names=N.endpoints, raw=names.map(n=>N.raw_public_types[n]);
  add("exact three endpoint names",eq(names.map(n=>n.split(".").at(-1)),["actual196_one_five_ten_eleven_thirteen_incoming","actual196_ten_four_seven_nine_incoming","actual196_ten_four_seven_nine_return_frontier"]));
  add("numeric explicit imported type count",api.explicit_imported_types===3&&N.explicit_imported_types===3);
  add("expected caller counts",eq(names.map(n=>N.explicit_argument_counts[n]),[11,9,9]));
  add("complete raw UTF8 lengths",eq(raw.map(x=>H(x).bytes),[1259,1682,4586]));
  add("complete raw character lengths",eq(raw.map(x=>x.length),[1201,1610,4396]));
  add("status records both length conventions",eq(status.raw_type_bytes,raw.map(x=>H(x).bytes))&&eq(status.raw_type_characters,raw.map(x=>x.length)));
  add("accepted direct imports only",eq(N.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  add("source declares explicit safe elaboration options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
  add("no unsupported tactic or proof escape",!/\b(sorry|admit|axiom|native_decide|by_contra|norm_num|implemented_by|unsafe)\b/.test(S));
  const decls=[...S.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)];
  add("complete36 declaration scope",decls.length===36&&decls.filter(x=>x[1]).length===33&&decls.filter(x=>!x[1]).length===3);
  add("whole source axiom-command endpoints",eq([...S.matchAll(/^#print axioms ([^\n]+)/gm)].map(x=>x[1]),names));
  add("whole imported audit axiom-command endpoints",eq([...A.matchAll(/^#print axioms ([^\n]+)/gm)].map(x=>x[1]),names));
  add("author status remains source-only",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&status.independent_source_review==="PENDING");
  add("author checks separately attributed",status.author_source_checks.passed===105&&status.author_source_checks.failed===0&&input.qualification.author_checks_attributed.reexecuted_here===false);
  add("no diagnostic rerun claimed",status.new_scalar_diagnostics.claims===7&&status.new_scalar_diagnostics.satisfying_valuations===35&&input.qualification.author_scalar_diagnostics_attributed.reexecuted_here===false);
  add("prior authorship disclosed without approval transfer",input.qualification.prior_authorship.current_incorporation_checked===true&&input.qualification.prior_authorship.prior_module_genuine_approval_granted_here===false);
  add("whole donor pin matches",samePin(R.donorSource.hash,provenance.donor));
  const donorNames=Object.keys(provenance.literal_private_declarations);
  add("twenty whole donor declarations",donorNames.length===20&&input.copied_body_records.length===20);
  for(const name of donorNames) {
    const current=extractDecl(S,name).trimEnd()+"\n",old=extractDecl(R.donorSource.content,name).trimEnd()+"\n";
    add("literal complete donor: "+name,current===old);
    add("recorded complete donor pin: "+name,samePin(H(current),provenance.literal_private_declarations[name]));
  }
  const TD=input.terminal_derivation;
  let transformed=extractDecl(R.donorSource.content,provenance.terminal_donor).trimEnd()+"\n";
  add("whole terminal donor retained",transformed===TD.donor_declaration);
  for(let i=0;i<TD.frames.length;i++) {
    const f=TD.frames[i],count=transformed.split(f.before).length-1;
    add("terminal derivation frame "+(i+1),count===f.count);
    transformed=transformed.split(f.before).join(f.after);
  }
  add("whole terminal declaration reconstructed",transformed===extractDecl(S,"actual196_one_five_ten_eleven_thirteen_incoming").trimEnd()+"\n"&&transformed===TD.current_declaration&&TD.complete_current_matches===true);
  add("nine exact author terminal frames",TD.frames.length===9&&eq(TD.frames,provenance.terminal_derivation_frames));
  const refs={foundation:"P196.Foundations.LychrelDigitSums",prefix:"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"};
  for(const [role,module] of Object.entries(refs)) {
    const row=union.providers.find(x=>x.module===module),saved=input.accepted_provider_rows.find(x=>x.module===module),pin=R[role].hash;
    add("literal accepted provider row: "+module,!!row&&eq(row,saved));
    add("complete accepted source content: "+module,!!row&&row.source.bytes===pin.bytes&&row.source.sha256===pin.sha256&&(row.source.git_blob??row.original_source_authority?.git_blob)===pin.git_blob&&typeof row.accepted_key==="string");
  }
  function namespaceAt(source,position) {
    const stack=[];
    for(const m of source.slice(0,position).matchAll(/^(namespace|section|end)(?:[ \t]+([A-Za-z0-9_.]+))?[ \t]*$/gm)) {
      if(m[1]==="end") stack.pop();
      else stack.push({kind:m[1],name:m[2]||""});
    }
    return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
  }
  add("fourteen complete accepted interfaces",input.accepted_interfaces.length===14);
  for(const inf of input.accepted_interfaces) {
    const r=[R.foundation,R.prefix].find(x=>x.path===inf.source_path&&x.ref===inf.source_ref);
    const short=inf.name.split(".").at(-1),m=r.content.match(new RegExp("^theorem "+short+"\\b","m"));
    const start=m.index+m[0].length,end=r.content.indexOf(":=",start),actual=r.content.slice(start,end);
    add("exact accepted interface: "+inf.name,actual===inf.raw_public_type&&samePin(H(actual),inf.type_pin)&&namespaceAt(r.content,m.index)+"."+short===inf.name);
  }
  const T=input.type_transport;
  add("complete parent literal prefix",raw[2].startsWith(raw[1])&&T.parent_raw===raw[1]&&T.child_raw===raw[2]&&T.parent_literal_prefix===true);
  add("exact2904-byte append",raw[2].slice(raw[1].length)===T.append&&H(T.append).bytes===2904&&raw[1]+T.append===raw[2]);
  const terminal=raw[0].slice(raw[0].indexOf("    8 ≤ W")).trim();
  add("whole terminal conclusion retained",terminal===T.terminal_conclusion);
  const mapping=T.simultaneous_identifier_substitution;
  add("exact simultaneous terminal map",eq(mapping,{k:"(((k-1)-1)-1)",d:"r",p:"s"}));
  const moved=terminal.replace(/\b(k|d|p)\b/g,x=>mapping[x]);
  add("whole terminal conclusion transported",moved===T.transported_terminal_conclusion&&raw[2].includes(moved)&&T.whole_terminal_found===true);
  const compact=x=>x.replace(/\s+/g," ");
  const pub=compact(raw[2]),first=compact(raw[1]),term=compact(raw[0]);
  const expected=[
    ["both first widths",[["L = W ∧ carry (columnSum p L) L = 0"],["L+1 = W ∧ carry (columnSum p L) L = 1"]],first],
    ["first NG prefix",["[5,2,3,9+5*e]"],first],
    ["first NG carries",["[0,0,0,0,e]","[0,0,0,1,1]"],first],
    ["first G prefix",["[9,14,2+9*a,7+9*b]"],first],
    ["first G carries",["[0,0,1,a,b]","[1,1,a,b,c]"],first],
    ["guard anchored to SAME p",["carry (columnSum p L) L = 0 → ∀ e : Nat, e ≤ 1 → columnSum p L 3 = 9+5*e →"],pub],
    ["SAME q prefix/carries",["[2,11,1,4+3*e]","[0,0,1,0,0]","[0,1,0,0,1-e]"],pub],
    ["SAME r prefix/carries",["[1,5,10,11+2*e]","[0,0,0,1,1]","[0,0,1,1,1-e]"],pub],
    ["terminal G prefix/carries",["[10,4+9*a,6+9*b,5+2*e+9*c]","[0,1,a,b,c]","[1,a,b,c,t]","(W = 8 → c = 1)"],term]
  ];
  for(const [name,tokens,text]of expected)add(name,tokens.flat().every(x=>text.includes(x)));
  add("old terminal guards correctly removed",!term.includes("b ≤ c")&&!term.includes("t ≤ c"));
  add("four complete all-index history joins",(raw[2].match(/∀ i : Nat, i < W →/g)||[]).length===4);
  add("four exact canonical predecessor clocks",[
    "Canonical (orbit 196 (k-1)) p L",
    "Canonical (orbit 196 ((k-1)-1)) q W",
    "Canonical (orbit 196 (((k-1)-1)-1)) r W",
    "Canonical (orbit 196 ((((k-1)-1)-1)-1)) s (W-1)"
  ].every(x=>pub.includes(x)));
  const frontier=compact(extractDecl(S,"actual196_ten_four_seven_nine_return_frontier"));
  add("SAME parent witnesses forwarded",frontier.includes("refine ⟨hW8,hk,hstrictP,p,L,hcanP,haP,hL,hnextP,hjoinP,hcases,?_⟩"));
  add("original e passed through both NG profiles",frontier.includes("incoming_five_two_three_family_profile (columnSum q J) J e haQ hJ he")&&frontier.includes("incoming_two_eleven_one_family_profile (columnSum r M) M e haR hM he"));
  add("full terminal API called on SAME r",frontier.includes("actual196_one_five_ten_eleven_thirteen_incoming (((k-1)-1)-1) W r e he hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"));
  add("original NG parameter supplied in parent",first.includes("∃ e : Nat, e ≤ 1 ∧")&&frontier.includes("intro hngP e he h3P"));
  const statements=[
    ["ng_zero_one_nine","(hn : NgCell x 0 1 9 a b) : x = 9+5*a ∧ b = 1"],
    ["ng_one_zero_three","(hn : NgCell x 1 0 3 a b) : x = 1 ∧ a = 0 ∧ b = 0"],
    ["ng_zero_zero_nine_five","(hn : NgCell x 0 0 (9+5*e) a b) : x = 4+3*e ∧ a = 0 ∧ b = 1-e"],
    ["ng_one_one_four_seven","(hn : NgCell x 1 1 (4+3*e) a b) : x = 11+2*e ∧ a = 1 ∧ b = 1-e"],
    ["growing_ten_four_seven_third_scalar","(_he : 7 = (x+1)%10+(14+a)%10) : x = 2+9*a"],
    ["growing_ten_four_seven_nine_fourth_scalar","(_he : 9 = (x+a)%10+(2+9*a+b)%10) : x = 7+9*b"],
    ["one_five_ten_eleven_thirteen_fourth_scalar","(_hemit : 11+2*e = (x+b)%10+(6+9*b+c)%10) : x = 5+2*e+9*c"]
  ];
  for(const [name,wanted]of statements) {
    const d=extractDecl(S,name),header=d.slice(0,d.indexOf(":= by"));
    add("complete inspected new scalar statement: "+name,compact(header).includes(wanted));
  }
  const width=extractDecl(S,"ten_four_seven_nine_width_eight");
  add("target width boundary uses same-array reflection/parity",width.includes("L = 5 ∨ L = 6 ∨ L = 7")&&width.includes("ha.2.2.2.1 1")&&width.includes("ha.2.2.2.1 2")&&width.includes("ha.2.2.2.2 3"));
  const twidth=extractDecl(S,"one_five_ten_eleven_thirteen_source_width_seven");
  add("terminal source boundary preserves all e/c choices",twidth.includes("L = 4 ∨ L = 5 ∨ L = 6")&&twidth.includes("(_he : e ≤ 1)")&&twidth.includes("h3 : p 3 = 5+2*e+9*c"));
  add("native authority stays false",input.qualification.native_acceptance===false&&input.qualification.lean_parse_verified===false&&input.qualification.observed_axioms===null);
  return {schema:"p196-task44-independent-source-api-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,node:N,unique_ordinary_reference_count:unique.size,unique_ordinary_reference_bytes:[...unique.values()].reduce((n,r)=>n+r.hash.bytes,0),native_acceptance:false};
}
