function checkD1SuccessorSource(I,U) {
  const checks=[];
  function req(ok,label){checks.push({label,pass:!!ok});}
  const rec=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  const body=role=>{const key=I.roles[role];if(!I.pool[key])throw Error("missing role "+role);return I.pool[key].body;};
  const parserBody=body("declaration_parser");
  const parse=Function(parserBody+";return parseDH16Declaration;")();
  function literal(s,name){
    const m=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m").exec(s);
    if(!m)throw Error("missing literal "+name);
    const rest=s.slice(m.index+m[0].length),next=/^(?:private )?(?:def|theorem) \w+/m.exec(rest);
    return s.slice(m.index,next?m.index+m[0].length+next.index:s.length).trim()+"\n";
  }
  function auditDeclarations(s){
    const marks=[...s.matchAll(/^example\b/gm)].map(m=>m.index),out=[];
    for(let j=0;j<marks.length;j++){
      let end=j+1<marks.length?marks[j+1]:s.indexOf("#print",marks[j]);
      if(end<0)end=s.length;
      out.push(parse(s.slice(marks[j],end).replace(/^example\b/,"theorem D1Audit"+j),"D1Audit"+j));
    }return out;
  }
  function between(s,start,end){const a=s.indexOf(start);if(a<0)throw Error("missing start");const b=s.indexOf(end,a+start.length);if(b<0)throw Error("missing end");return s.slice(a+start.length,b).trim();}
  function arrows(s){let depth=0,n=0;for(const c of s){if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c==="→"&&depth===0)n++;}return n;}
  for(const [key,p]of Object.entries(I.pool)){
    req(eq(rec(p.body),p.record)&&key===p.record.computed_git_blob,"whole body "+key);
  }
  req(Object.keys(I.pool).length===I.whole_body_count,"complete pooled-body count");
  req(I.selected.source.computed_git_blob==="364c4c20eab1ba60784a0eba7a484a54d579c293","fixed selected source");
  req(I.selected.audit.computed_git_blob==="fa7816b507eab644026d7bad3f4701f0383eb7b1","fixed selected audit");
  req(I.roles.parent_source==="3b66f6b328f31b03122074faaae7acfc1a3255c1","fixed parent");
  req(I.roles.parent_audit==="e049309ff5f7947e76a74c17202dbd24d321e7e8","fixed parent audit");
  const S=body("source"),A=body("audit"),P=body("parent_source");
  const M=JSON.parse(body("operand_map")),V=JSON.parse(body("inverse")),H=JSON.parse(body("history"));
  const p=parse(P,I.parent_endpoint),d=parse(S,I.endpoint),aa=auditDeclarations(A);
  req(d.header===p.header&&d.header===M.original_header,"literal original63 header");
  req(d.args.length===63&&JSON.stringify(d.args)===JSON.stringify(p.args),"all63 named arguments");
  req(d.result==="("+p.result+") ∧\n    ("+M.added_result+")","whole parent retained as first conjunct");
  req(d.result===M.selected_result&&p.result===M.whole_parent_result,"whole declared result map");
  req(S.startsWith("import "+I.parent_module+"\n"),"exact parent import");
  req(A.startsWith("import "+I.module+"\n"),"exact audit import");
  req(S.includes("namespace "+I.module+"\n")&&S.trim().endsWith("end "+I.module),"exact module namespace");
  const call=between(d.proof,I.parent_module+"."+I.parent_endpoint,"\n  refine").split(/\s+/);
  req(JSON.stringify(call)===JSON.stringify(p.args),"exact single parent63 call");
  req((d.proof.match(new RegExp(I.parent_endpoint,"g"))||[]).length===1,"parent theorem applied once");
  req(aa.length===2,"two complete imported audit examples");
  for(let j=0;j<aa.length;j++)req(aa[j].header===d.header,"audit header "+j);
  req(aa[0].result===d.result,"full63 audit literal result");
  req(aa[1].result===M.added_result,"full67 conditional audit literal result");
  req(arrows(aa[1].result)===4&&63+arrows(aa[1].result)===67,"four returned inlets, complete arity67");
  req(A.includes("intro hDT hRT hGuardT hDX"),"conditional audit binds all four names");
  const auditHead=I.module+"."+I.endpoint;
  req(JSON.stringify(aa[0].proof.slice(aa[0].proof.indexOf(auditHead)+auditHead.length).trim().split(/\s+/))===JSON.stringify(p.args),"full63 audit exact operands");
  req(JSON.stringify(between(aa[1].proof,auditHead,").2").split(/\s+/))===JSON.stringify(p.args),"full67 audit exact frame operands");
  req(A.includes(").2 hDT hRT hGuardT hDX"),"full67 audit applies four returned inlets");
  req(S.includes("#print axioms "+I.endpoint+"\n"),"local source axiom query");
  req(A.includes("#print axioms "+auditHead+"\n"),"full qualified imported axiom query");
  req(!/\b(?:sorry|admit)\b/.test(S+A),"no sorry or admit");
  req(!/\b(?:omega|unfold)\b/.test(d.proof),"public proof has no solver or unfold");
  req(d.proof.includes("intro hDT hRT hGuardT hDX"),"returned conditional order");
  req(d.proof.includes("(hWhole.2 hDT hRT hGuardT).2.2 hDX"),"Root D1 row projection");
  req(d.proof.includes("(((hWhole.1.1.2 hDT).2 hRT).2 hGuardT)"),"RT8 fourteen-group projection");
  req(d.proof.includes("hWhole.1.1.1.2 hDT"),"three-growing E/A ancestor projection");
  req(!M.common_result.includes("i+9<L"),"no strictY<L conclusion added");
  req(!d.header.includes("hGuardY")&&!d.header.includes("i+9"),"no Y room or guard input");
  req(!/column_constraints f L \(i\+9\)|growing_balance f L \(i\+9\)/.test(d.proof),"no F-column call at Y");
  const names=[...S.matchAll(/^private theorem (d1_\w+)/gm)].map(x=>x[1]);
  req(names.length===18,"eighteen new scalar/index helpers");
  req(JSON.stringify(names)===JSON.stringify(M.new_helpers.map(x=>x.name)),"helper assessment coverage/order");
  for(const h of M.new_helpers){
    const actual=parse(S,h.name);
    req(actual.header===h.header&&actual.result===h.result&&actual.declaration===h.body,"helper full type/body "+h.name);
    req(eq(rec(h.body),h.record),"helper identity "+h.name);
    req(h.nat_value_arguments<=5&&typeof h.manual_assessment==="string"&&h.manual_assessment.length>30,"bounded manual helper assessment "+h.name);
  }
  req(M.copied_declarations.length===14,"fourteen complete literal copies");
  for(const c of M.copied_declarations){
    const donor=I.pool[c.donor.computed_git_blob];
    req(!!donor&&eq(donor.record,c.donor),"copied donor identity "+c.name);
    req(literal(S,c.name)===c.body&&literal(donor.body,c.name)===c.body,"literal copied declaration "+c.name);
    req(eq(rec(c.body),c.record),"copied declaration bytes "+c.name);
  }
  req(M.conclusion_group_order.length===13,"thirteen new conclusion groups");
  req(M.full_audit_arities.join(",")==="63,67","audit scope metadata");
  req(M.strict_y_room===false&&M.guard_y_assumed===false&&M.guard_y_derived===true,"explicit boundary and derived guard");
  for(const x of ["hAMap","hEMap","hDMap","hUMap","hRMap","hQMap","hSMap"])req(d.proof.includes("have "+x+" :"),"SAME Y map "+x);
  for(const x of ["hAE (i+9) hY1","hED (i+9) hY2","hDU (i+9) hY3","hUR (i+9) hY3","hRQ (i+9) hY3","hQS (i+9) hY3","hSV (i+9) hY4"])req(d.proof.includes(x),"exact map width "+x);
  req(d.proof.includes("d1_e_output_upper")&&d.proof.includes("hDUpper hULower hDMap"),"E upper and reflectedU lower feed all-nine collapse");
  req(d.proof.includes("hEUpper")&&d.proof.includes("small_f_next_offset_three (a (i+9)) 7"),"E7 and both A4/13 branches");
  req(d.proof.includes("double_guard_nine 1 1").valueOf(),"guardY derived from existing exact interface");
  req(d.proof.includes("⟨hLDY,hLUY,hLRY,hLQY,hLSY,hLVY⟩")&&d.proof.includes("⟨hBDY,hBUY,hBRY,hBQY,hBSY,hBVY⟩"),"all incoming Y ports retained");
  req(d.proof.includes("⟨hLDZ,hLUZ,hLRZ,hLQZ,hLSZ,hLVZ⟩")&&d.proof.includes("⟨hBDZ,hBUZ,hBRZ,hBQZ,hBSZ,hBVZ⟩"),"all outgoing Z ports retained");
  req(V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3,"complete2/2/2/3 inverse");
  for(const st of V.stages){
    const before=V.pool[st.before_record.computed_git_blob],after=V.pool[st.after_record.computed_git_blob];
    req(eq(rec(before.body),st.before_record)&&eq(rec(after.body),st.after_record),"inverse whole records "+st.role);
    req(st.position_utf16===0&&st.position_utf8===0&&st.before_text==="","additive creation position "+st.role);
    req(before.body.slice(0,st.position_utf16)+st.after_text+before.body.slice(st.position_utf16+st.before_text.length)===after.body,"forward inverse "+st.role);
    req(after.body.slice(0,st.position_utf16)+st.before_text+after.body.slice(st.position_utf16+st.after_text.length)===before.body,"reverse inverse "+st.role);
  }
  req(V.pairs.every(x=>x.stage_ids.length===1)&&V.donor_sources_unmodified===true,"unmodified donors and exact pair map");
  req(H.source_changes_after_first_complete.length===0,"selected first pair unchanged");
  req(I.manual_topics.length===13&&M.manual_topics.length===13,"thirteen substantive manual topics retained");
  req(I.operations.native_invocations===0&&I.operations.finite_invocations===0&&I.operations.ancestor_gates===0,"no native/finite/ancestor replay");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-r179-433-d1-successor-source-checks-v1",status:failed.length?"SOURCE_COMPARISON_FAILED":"SOURCE_COMPARISON_PASS_UNCOMPILED",source:I.selected.source,audit:I.selected.audit,checks,failed,check_count:checks.length,pass_count:checks.length-failed.length,manual_topics:I.manual_topics.length,new_helper_count:18,native_invocations:0,finite_invocations:0,ancestor_gates:0};
}