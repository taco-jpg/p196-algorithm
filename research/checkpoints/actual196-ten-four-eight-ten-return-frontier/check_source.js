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

function extractDecl(src,name){const re=/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm;const all=[...src.matchAll(re)],i=all.findIndex(m=>m[1]===name);if(i<0)throw Error("missing "+name);let out=src.slice(all[i].index,i+1<all.length?all[i+1].index:src.indexOf("\nend ",all[i].index));out=out.replace(/\n\/--(?:(?!\/--)[\s\S])*?-\/\s*$/,"\n");return out.trimEnd()+"\n\n";}

function checkTask43(input,H){
 const tests=[],test=(name,pass)=>tests.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M=input.module,S=input.source,A=input.audit,P=input.api,refs=input.ordinary_references;
 const ref=(commit,path)=>{const f=refs.find(x=>x.ref===commit&&x.path===path);if(!f)throw Error("Missing whole input "+commit+":"+path);return f;};
 const node=buildInventoryNode({module:M,task:43,source_text:S,audit_text:A,api_text:JSON.stringify(P),source:input.source_hash,audit:input.audit_hash},H);
 tests.push(...node.checks);
 test("Actual source core",input.source_commit==="c6b70837e51d03fb0a1c9619579eb038e4d5c77c");
 test("Actual partial source parent",input.partial_stage.commit==="343dafeb1d3b0e3fe87855e18e847455cbf9b12d");
 test("Three complete endpoints",P.full_type_count===3&&P.explicit_imported_types===3&&Object.keys(node.node.raw_public_types).length===3);
 test("Exact1250/1644/4664 complete raw bytes",eq(Object.values(node.node.raw_public_types).map(x=>H(x).bytes),[1250,1644,4664]));
 test("Nine callers for each full endpoint",eq(Object.values(node.node.explicit_argument_counts),[9,9,9]));
 test("Complete source native remains pending",P.native_acceptance===false&&input.scope.native_acceptance===false);
 test("No bypass or unsupported NormNum tactic",!/\b(sorry|admit|axiom|native_decide|norm_num)\b/.test(S));
 for(const f of refs)test("Whole ordinary input "+f.ref+":"+f.path,f.complete===true&&eq(H(f.content),f.hash));
 test("Exactly8 complete ordinary inputs",refs.length===8);
 test("Exactly22 original private donors",input.helpers.length===22);
 for(const h of input.helpers){
   const f=ref(h.source.commit,h.source.path);
   test("Literal donor body "+h.name,extractDecl(f.content,h.name)===h.text&&eq(H(h.text),h.hash)&&eq(f.hash,h.source_hash));
   const donor=input.compatibility.donors.find(d=>d.name===h.name),cur=extractDecl(S,h.name);
   test("Qualified current donor body "+h.name,eq(H(cur),donor.current_body_hash)&&donor.literal_current===(cur===h.text));
 }
 const pubNames=[...S.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]);
 test("Complete declaration inventory",([...S.matchAll(/^(?:private )?(?:theorem|def|abbrev) (\S+)/gm)]).length===36);
 for(const n of pubNames.slice(0,2)){
   test("Whole prior public declaration "+n,extractDecl(S,n)===extractDecl(input.partial_stage.source,n));
   test("Whole prior public type "+n,P.raw_public_types[M+"."+n]===input.partial_stage.api.raw_public_types[M+"."+n]);
 }
 const sourcePartial=refs.find(f=>f.ref===input.partial_stage.commit&&f.path.endsWith("TenFourEightTenReturnFrontier.lean.txt"));
 const auditPartial=refs.find(f=>f.ref===input.partial_stage.commit&&f.path.endsWith("ImportedAudit.lean.txt"));
 test("Partial text origins are actual complete files",sourcePartial.content===input.partial_stage.source&&auditPartial.content===input.partial_stage.audit);
 const x=input.type_extension;
 test("Parent full1644-byte type binding",P.raw_public_types[x.parent_name]===x.parent_raw_type&&H(x.parent_raw_type).bytes===1644&&eq(H(x.parent_raw_type),x.parent_pin));
 test("Child full4664-byte type binding",P.raw_public_types[x.child_name]===x.child_raw_type&&H(x.child_raw_type).bytes===4664&&eq(H(x.child_raw_type),x.child_pin));
 test("Exact3020-byte reversible insertion",x.frame.before===" "&&x.parent_raw_type.endsWith(x.frame.before)&&x.frame.offset_utf16===x.parent_raw_type.length-1&&x.child_raw_type===x.parent_raw_type.slice(0,-1)+x.frame.after&&H(x.child_raw_type).bytes-H(x.parent_raw_type).bytes===3020);
 test("Entire original NG/G parent retained",x.child_raw_type.startsWith(x.parent_raw_type.slice(0,-1)));
 const t=x.terminal_supplier,terminalKey=M+".actual196_one_five_ten_fifteen_incoming";
 test("Entire1250-byte terminal supplier type",t.full_supplier_type===P.raw_public_types[terminalKey]&&H(t.full_supplier_type).bytes===1250);
 const sep=t.full_supplier_type.indexOf(" :\n");
 test("Entire terminal conclusion recovered",t.original_conclusion===t.full_supplier_type.slice(sep+3).trim());
 const subst={k:"(((k-1)-1)-1)",d:"r",p:"s"};
 test("Explicit simultaneous capture-avoiding substitution",eq(t.substitutions,subst)&&t.transported_conclusion===t.original_conclusion.replace(/\b(k|d|p)\b/g,n=>subst[n]));
 test("Only fixed indentation added",t.indented_transport===t.transported_conclusion.split("\n").map((l,i)=>i?"          "+l:l).join("\n"));
 test("Whole terminal conclusion appears under SAME guard",x.frame.after.includes(t.indented_transport)&&x.frame.after.startsWith(" ∧\n        (carry (columnSum p L) L = 0 →"));
 test("Complete parent proof application",S.includes("actual196_ten_four_eight_ten_incoming k W d hcanon hW h0 h1 h2 h3"));
 test("Exact same first p,L returned",S.includes("⟨hW8,hk,hstrictP,p,L,hcanP,haP,hL,hnextP,hjoinP,hcases,?_⟩"));
 test("Whole terminal proof transported on SAME r",S.includes("actual196_one_five_ten_fifteen_incoming\n    (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2")&&S.includes("hpreR,hlowR,hhighR,hterminal⟩"));
 test("Both first alternatives explicitly proved",S.includes("Or.inl ⟨hLW,hng,hpre,hlow,hhigh⟩")&&S.includes("Or.inr ⟨hplus,hg,a,b,c,hab,hbb,hcb,hpre,hlow,hhigh⟩"));
 test("The fourth1 growing exclusion is not inherited",!S.includes("ten_four_eight_one_forces_nongrowing"));
 test("First G all correlated ports retained",x.parent_raw_type.includes("[9,14,3+9*a,7+9*b]")&&x.parent_raw_type.includes("[0,0,1,a,b]")&&x.parent_raw_type.includes("[1,1,a,b,c]"));
 test("Terminal G all correlated ports retained",t.original_conclusion.includes("[10,4+9*a,6+9*b,9+9*c]")&&t.original_conclusion.includes("[0,1,a,b,c]")&&t.original_conclusion.includes("[1,a,b,c,t]")&&t.original_conclusion.includes("b ≤ c ∧ t ≤ c")&&t.original_conclusion.includes("W = 8 → c = 1"));
 test("Both short-width proofs use actual array constraints",S.includes("five_two_four_five_width_eight")&&S.includes("nine_fourteen_three_seven_source_width_seven")&&S.includes("ha.2.2.2.2 3 (by omega) (by omega)"));
 test("Complete nested actual clocks retained",x.child_raw_type.includes("Canonical (orbit 196 ((k-1)-1)) q W")&&x.child_raw_type.includes("Canonical (orbit 196 (((k-1)-1)-1)) r W")&&x.child_raw_type.includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) s (W-1)"));
 test("Full all-index canonical joins remain",([...x.child_raw_type.matchAll(/∀ i : Nat, i < W →/g)]).length===4);
 const base=input.import_closure,authority=ref(base.accepted_base_authority.commit,base.accepted_base_authority.path),union=JSON.parse(authority.content);
 const selected=union.providers.filter(p=>base.accepted_base_modules.includes(p.module));
 test("Accepted base manifest exact binding",eq(authority.hash,{bytes:base.accepted_base_authority.bytes,sha256:base.accepted_base_authority.sha256,git_blob:base.accepted_base_authority.git_blob}));
 test("Both whole accepted base rows retained",selected.length===2&&eq(selected,base.accepted_base_rows));
 test("Only Foundation and Prefix are imports",eq(node.node.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 test("Minimal unaccepted closure1/full3",base.module_count===1&&base.full_endpoint_count===3&&base.ordered_modules.length===1&&base.ordered_modules[0].module===M);
 test("Current source/audit are exact closure targets",base.ordered_modules[0].source.commit===input.source_commit&&base.ordered_modules[0].audit.commit===input.compatibility.original_audit_origin&&base.ordered_modules[0].audit_alias.commit===input.source_commit&&base.ordered_modules[0].source.git_blob===H(S).git_blob&&base.ordered_modules[0].audit.git_blob===H(A).git_blob);
 test("Copied donors add no imports",base.copied_not_imported.length===2&&base.copied_not_imported.every(m=>!node.node.direct_imports.includes(m)));
 for(const g of input.genuine_donor_scopes){const f=ref(g.commit,g.path),j=JSON.parse(f.content);test("Separate unchanged genuine scope "+j.module,j.status==="SOURCE_API_PASS_NATIVE_PENDING"&&j.native_acceptance===false&&j.checks_failed===0&&j.module===g.module&&j.checks_passed===g.checks_passed);}
 const lookup=input.genuine_donor_scopes.find(g=>g.module.endsWith(".NineFourteenIncomingObstructions"));
 const lr=JSON.parse(ref(lookup.commit,lookup.path).content);
 test("Existing9/14 cuts do not cover first G third3/12",Object.values(lr.raw_public_types).every(r=>/columnSum d W 2 = (?:0|18)|nextColumns p L 2 = (?:0|18)/.test(r)));
 test("Only3 stated fixed NG profiles",input.paired_cell_examples.length===3);
 for(const p of input.paired_cell_examples){
   test("Fixed profile port dimensions "+p.name,p.branch==="nongrowing"&&p.target.length===4&&p.source.length===4&&p.low.length===5&&p.high.length===5);
   for(let i=0;i<4;i++){const v=p.source[i],lo=p.low[i],hi=p.high[i],a=p.low[i+1],b=p.high[i+1],y=p.target[i];test("Stated fixed NgCell "+p.name+"/"+i,v<=18&&a<=1&&b<=1&&a===Math.floor((v+lo)/10)&&hi===Math.floor((v+b)/10)&&y+10*(a+hi)===2*v+lo+b);}
 }
 test("Terminal scalar consultation is explicitly limited",input.scalar_consultation.agent==="/root/native117_retry"&&input.scalar_consultation.scope.includes("not a source/API review"));
 test("Separate first and terminal bit scopes documented",eq(input.history_ports.first_alternatives[1].bits,["aG","bG","cG"])&&eq(input.history_ports.nongrowing_continuation[2].bits,["aT","bT","cT","tT"]));
 test("Both remaining actual ports remain open",input.next_actual_ports.length===2&&input.next_actual_ports.every(x=>x.excluded===false));
 test("No native/original/ref/workflow actions",input.scope.lean_processes===0&&input.scope.original_requests===0&&input.scope.opaque_object_reads===0&&input.scope.ref_mutations===0&&input.scope.workflow_actions===0);
 test("No census or accepted-proof replay",input.scope.new_scalar_census===0&&input.scope.new_graph_census===0&&input.scope.accepted_proof_replays===0);
 test("Current native cohort unchanged",input.scope.current_native_gate_changed===false&&base.current_native_gate_changed===false);
 test("All3 qualified source and audit prints",pubNames.every(n=>S.includes("#print axioms "+M+"."+n)&&A.includes("#print axioms "+M+"."+n)));

 const comp=input.compatibility;
 test("Five private compatibility frames",comp.frames.length===5&&comp.before_core==="b21da7e0675c9cfe3cbb675f3dfe22622711fa0d");
 test("Whole original full-source binding",eq(H(comp.before_source),comp.before_source_hash)&&H(comp.before_source).bytes===37106&&H(comp.before_source).git_blob==="3f11b0307ac23a29191cfce3951e945ac3677865");
 let forward=comp.before_source;
 for(const f of [...comp.frames].reverse()){
   test("Exact compatibility forward frame "+f.old_line,forward.slice(f.offset_utf16,f.offset_utf16+f.before.length)===f.before);
   forward=forward.slice(0,f.offset_utf16)+f.after+forward.slice(f.offset_utf16+f.before.length);
   const lines=f.before.trimEnd().split("\n"),m=lines[0].match(/^(\s*)by_contra (\S+)$/),indent=m[1],binder=m[2];
   const expected=indent+"by_cases "+binder+" : "+f.proposition+"\n"+indent+"· exact "+binder+"\n"+indent+"· apply False.elim\n"+lines.slice(1).map(l=>l.trim()?"  "+l:l).join("\n")+"\n";
   test("Unchanged negative proof with explicit cases "+f.old_line,f.after===expected&&f.binder===binder);
 }
 test("Forward restores complete current source",forward===S);
 let backward=S;
 for(const f of [...comp.frames].reverse()){
   test("Exact compatibility inverse frame "+f.old_line,backward.slice(f.current_offset_utf16,f.current_offset_utf16+f.after.length)===f.after);
   backward=backward.slice(0,f.current_offset_utf16)+f.before+backward.slice(f.current_offset_utf16+f.after.length);
 }
 test("Inverse restores complete original source",backward===comp.before_source);
 const header=s=>{const a=s.indexOf(":= by");return s.slice(0,a>=0?a:s.indexOf(":="));};
 for(const row of comp.declarations){const a=extractDecl(comp.before_source,row.name),b=extractDecl(S,row.name);test("Whole compatibility declaration "+row.name,header(a)===header(b)&&row.header_unchanged===true&&row.whole_unchanged===(a===b)&&eq(H(a),row.before)&&eq(H(b),row.after));}
 test("All three whole public proofs unchanged",pubNames.every(n=>extractDecl(comp.before_source,n)===extractDecl(S,n)));
 test("Exactly31 whole declarations and36 headers unchanged",comp.declarations.length===36&&comp.declarations.filter(r=>r.whole_unchanged).length===31&&comp.declarations.every(r=>r.header_unchanged));
 test("Current20 literal and2 modified copied donors",comp.donors.filter(r=>r.literal_current).length===20&&comp.donors.filter(r=>!r.literal_current).length===2);
 test("Unavailable by_contra removed without closed-goal decide",!/\bby_contra\b|^\s+decide\s*$/m.test(S));
 test("Compatibility does not alter imports or options",eq(S.match(/^(?:import|set_option) .+$/gm),comp.before_source.match(/^(?:import|set_option) .+$/gm)));
 test("Preflight144/0 remains historical",comp.historical_preflight_author_checks===144&&comp.historical_preflight_author_checks_are_not_current_acceptance===true);
 const failures=tests.filter(x=>!x.pass);
 return{schema:"p196-task43-source-author-checks-v1",status:failures.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",checks_passed:tests.length-failures.length,checks_failed:failures.length,checks:tests,failures,source_commit:input.source_commit,source:input.source_hash,audit:input.audit_hash,full_endpoint_count:3,source_api_genuine:false,native_acceptance:false,lean_processes:0,new_scalar_census:0,new_graph_census:0,accepted_proof_replays:0,original_requests:0,original196_status:"UNDECIDED"};
}
