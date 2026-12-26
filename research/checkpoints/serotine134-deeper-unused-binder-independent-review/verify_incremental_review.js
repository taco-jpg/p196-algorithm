function verify(input, hashText) {
  const checks=[];
  const check=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail});
  const f=input.files, b=f.baseline_source.content, s=f.source.content, a=f.audit.content;
  for(const [name,r] of Object.entries(f)){
    const actual=hashText(r.content);
    check(name+".bytes",actual.bytes===r.pin.bytes);
    check(name+".sha256",actual.sha256===r.pin.sha256);
    check(name+".git_blob",actual.git_blob===r.pin.git_blob);
  }
  const peer=JSON.parse(f.baseline_peer.content),api=JSON.parse(f.api.content);
  const repair=JSON.parse(f.repair.content),diag=JSON.parse(f.diagnostic.content);
  const old="(hx : x ≤ 18)",now="(_hx : x ≤ 18)";
  const count=(t,q)=>t.split(q).length-1;
  const names=["grow_five_after_ten","grow_ten_after_affine_four","grow_nine_after_affine_six"];
  check("exact_three_old_binders",count(b,old)===3);
  check("exact_three_new_binders",count(s,now)===3&&count(s,old)===0);
  check("whole_source_forward_exact",b.split(old).join(now)===s);
  check("whole_source_inverse_exact",s.split(now).join(old)===b);
  check("byte_delta_three",hashText(s).bytes-hashText(b).bytes===3);
  check("whole_audit_exact",a===f.baseline_audit.content);
  const decls=t=>{
    const ms=[...t.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];
    return ms.map((m,i)=>{
      const end=i+1<ms.length?ms[i+1].index:t.indexOf("\n#print axioms ",m.index);
      const text=t.slice(m.index,end<0?t.length:end).trimEnd();
      const pos=text.indexOf(":=");
      return {name:m[3],private:!!m[1],kind:m[2],text,head:text.slice(0,pos),body:text.slice(pos+2)};
    });
  };
  const bd=decls(b),sd=decls(s);
  check("declaration_inventory_exact",JSON.stringify(bd.map(d=>[d.name,d.private,d.kind]))===JSON.stringify(sd.map(d=>[d.name,d.private,d.kind])));
  check("exact_21_declarations",sd.length===21);
  const declarationBindings=[];
  for(let i=0;i<sd.length;i++){
    const x=sd[i],y=bd[i],changed=names.includes(x.name);
    check("declaration."+x.name+".body_exact",x.body===y.body);
    check("declaration."+x.name+".head",changed?y.head.replace(old,now)===x.head:x.head===y.head);
    if(changed){
      check(x.name+".single_binder_only",count(y.head,old)===1&&count(x.head,now)===1);
      check(x.name+".no_hx_reference",!/\b_?hx\b/.test(x.body)&&!y.head.slice(y.head.indexOf(old)+old.length).match(/\bhx\b/));
    }
    declarationBindings.push({name:x.name,private:x.private,changed_binder:changed,before:hashText(y.text),after:hashText(x.text),proof_body_exact:x.body===y.body});
  }
  const pubs=sd.filter(d=>!d.private),examples=[...a.matchAll(/^example([\s\S]*?) :=\n  ([^\n]+)/gm)];
  const module="P196.Actual196NongrowthAdjacency.TenFourSixZeroDeeperIncomingProfile";
  const endpoints=pubs.map(d=>module+"."+d.name);
  check("exact_three_public_endpoints",pubs.length===3&&examples.length===3);
  check("baseline_endpoint_order",JSON.stringify(endpoints)===JSON.stringify(peer.endpoints));
  check("current_api_endpoint_order",JSON.stringify(endpoints)===JSON.stringify(api.endpoints));
  const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},audit_applications:{},type_pins:{},raw_source_audit_types_equal:{}};
  for(let i=0;i<pubs.length;i++){
    const p=pubs[i],ep=endpoints[i];
    const raw=p.head.slice(("theorem "+p.name).length),araw=examples[i][1]+" ";
    const pt=raw.trim(),at=araw.trim();
    const args=peer.argument_names[ep];
    maps.full_public_types[ep]=pt;maps.full_expanded_types[ep]=at;
    maps.raw_public_types[ep]=raw;maps.raw_expanded_types[ep]=araw;
    maps.argument_order[ep]=args;maps.audit_applications[ep]=examples[i][2];
    maps.type_pins[ep]={public:hashText(pt),audit:hashText(at),raw_public:hashText(raw),raw_audit:hashText(araw)};
    maps.raw_source_audit_types_equal[ep]=raw===araw;
    check(ep+".full_type_exact",pt===at);
    check(ep+".baseline_type_exact",pt===peer.full_public_types[ep]&&at===peer.full_expanded_types[ep]);
    check(ep+".current_api_exact",pt===api.full_public_types[ep]&&at===api.full_expanded_types[ep]);
    check(ep+".raw_current_api",raw===api.raw_public_types[ep]&&araw===api.raw_expanded_types[ep]);
    check(ep+".audit_full_application",examples[i][2]===ep+" "+args.join(" "));
    const binderNames=[...raw.matchAll(/\((\w+)\s*:/g)].map(m=>m[1]);
    check(ep+".all_nine_callers",args.length===9&&JSON.stringify(binderNames)===JSON.stringify(args));
    check(ep+".unchanged_clock",pt.includes(i===2?"(hg : carry p L = 1)":"(hng : carry p L = 0)"));
    check(ep+".unchanged_width",pt.includes("(hL : 4 ≤ L)"));
  }
  const prints=t=>[...t.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1]);
  check("source_prints_full_order",JSON.stringify(prints(s))===JSON.stringify(endpoints));
  check("audit_prints_full_order",JSON.stringify(prints(a))===JSON.stringify(endpoints));
  check("prints_inside_source_namespace",s.indexOf("namespace "+module)<s.indexOf("#print axioms ")&&s.lastIndexOf("#print axioms ")<s.indexOf("end "+module));
  check("source_only_foundation_import",JSON.stringify([...s.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  check("audit_only_target_import",JSON.stringify([...a.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]))===JSON.stringify([module]));
  check("resource_options_unchanged",JSON.stringify([...s.matchAll(/^set_option [^\n]+/gm)].map(m=>m[0]))===JSON.stringify([...b.matchAll(/^set_option [^\n]+/gm)].map(m=>m[0])));
  check("no_linter_disable",!/set_option\s+linter|warningAsError\s+false/.test(s));
  check("no_holes_custom_axioms_unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/^#print axioms .*$/gm,"")));
  check("genuine_prior_schema",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&peer.blockers.length===0);
  check("genuine_prior_bindings",peer.reviewed_commit===f.baseline_source.commit&&peer.source.sha256===f.baseline_source.pin.sha256&&peer.audit.sha256===f.baseline_audit.pin.sha256);
  check("repair_metadata_exact",JSON.stringify(repair.affected_private_theorems)===JSON.stringify(names)&&repair.exact_substitution.before===old&&repair.exact_substitution.after===now&&repair.exact_substitution.occurrences===3);
  check("repair_origin_exact",repair.before_origin_commit===f.baseline_source.commit&&repair.before_origin_path===f.baseline_source.path&&repair.before_sha256===f.baseline_source.pin.sha256&&repair.after_sha256===f.source.pin.sha256);
  check("saved_diagnostic_exact_errors",diag.compiler_errors.length===3&&diag.compiler_errors.every(x=>/error: unused variable .hx./.test(x)));
  check("diagnostic_exact_line_bindings",diag.compiler_errors.every((e,i)=>e.includes(":"+[127,136,147][i]+":")&&b.split("\n")[[127,136,147][i]-1].includes(old)&&s.split("\n")[[127,136,147][i]-1].includes(now)));
  check("strict_compile_status_retained",diag.failed_stage.kind==="compile"&&diag.failed_stage.status==="FAILED"&&diag.failed_stage.returncode===1&&diag.failed_stage.command.includes("-DwarningAsError=true"));
  check("failed_source_exact",diag.failed_stage.source_hashes_before[module]===f.baseline_source.pin.sha256&&diag.failed_stage.source_hashes_after[module]===f.baseline_source.pin.sha256);
  check("no_failed_object",diag.failed_stage.object_hashes_before[module]===null&&diag.failed_stage.object_hashes_after[module]===null);
  check("original_identity",diag.original_identity.run_id===51922331709&&diag.original_identity.job_id===160532309353&&diag.original_identity.run_attempt===1&&diag.original_identity.head==="278e7b0c491c5588f554e228ecae85f02a860431");
  check("no_timeout_or_interruption",diag.failed_stage.timed_out===false&&diag.failed_stage.interrupted===false);
  check("saved_original_endpoint_closed",diag.original_endpoint==="ACQUIRED_ONCE_CLOSED"&&diag.native_retry_executed===false);
  check("accepted_siblings_separate",diag.newly_accepted_modules_not_retried.length===2&&diag.newly_accepted_modules_not_retried.every(x=>x.module!==module));
  check("core_underscore_linter_rule",f.core_linter.content.includes('if s.startsWith "_" then return true'));
  check("conditional_scope_unchanged",peer.canonical_composition_present===false&&!/\bCanonical\b/.test(s)&&!/\borbit\b/.test(s));
  return {schema:"p196-r134-deeper-unused-binder-static-review-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,declaration_bindings:declarationBindings,module,endpoints,...maps,source_axiom_commands:prints(s),audit_axiom_commands:prints(a),native_acceptance:false,native_calls:0};
}
