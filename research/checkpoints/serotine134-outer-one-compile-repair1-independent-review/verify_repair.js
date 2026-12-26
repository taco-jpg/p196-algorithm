"use strict";
function reviewRepair(input, textInputs, manifest, hashText) {
  const checks = [];
  const check = (name, condition, evidence, lane="outer") => {
    checks.push({name, pass:!!condition, lane, evidence:evidence===undefined?null:evidence});
  };
  const equal = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const copies = (text,part) => text.split(part).length-1;
  const imports = text => [...text.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
  const options = text => [...text.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
  const commands = text => [...text.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
  function publics(text) {
    return [...text.matchAll(/^theorem ([A-Za-z_][A-Za-z0-9_]*)\s*([\s\S]*?) := by\n/gm)]
      .map(m=>({name:m[1],type:m[2].trim(),bodyStart:m.index+m[0].length,start:m.index}));
  }
  function examples(text) {
    return [...text.matchAll(/^example\s+([\s\S]*?) := by\n\s+exact ([A-Za-z0-9_.]+)([\s\S]*?)(?=\n#print axioms)/gm)]
      .map(m=>({type:m[1].trim(),endpoint:m[2],arguments:m[3].trim()}));
  }
  function declarations(text) {
    const hits=[...text.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
    const result={};
    for(let i=0;i<hits.length;i++){
      const start=hits[i].index;
      const end=i+1<hits.length?hits[i+1].index:text.indexOf("\n#print axioms",start);
      result[hits[i][1]]=text.slice(start,end<0?text.length:end).replace(/\s*\/--[\s\S]*$/,"").trimEnd();
    }
    return result;
  }
  for(const [key,text] of Object.entries(textInputs)){
    const pin=manifest.inputs[key], actual=hashText(text);
    check("input bytes "+key,actual.bytes===pin.bytes,actual.bytes,"shared");
    check("input SHA256 "+key,actual.sha256===pin.sha256,actual.sha256,"shared");
    check("input Git blob "+key,actual.git_blob===pin.git_blob,actual.git_blob,"shared");
  }
  check("reviewed pair exact",manifest.reviewed_commit==="ac73eaaf7c8555e4b4a88f852ce2cf8834cb36ba");
  check("baseline failed pair exact",input.delta.failed_pair==="11b45a39ac476ffb78569d2365d3e82d25ac0bd6");
  check("exact source patch count",input.delta.source_patches.length===3);
  let forward=input.old_source;
  for(const [i,p] of input.delta.source_patches.entries()){
    check("source forward patch unique "+i,copies(forward,p.before)===1,p.label);
    forward=forward.replace(p.before,p.after);
  }
  check("complete source forward equality",forward===input.source);
  let inverse=input.source;
  for(const [i,p] of [...input.delta.source_patches].reverse().entries()){
    check("source inverse patch unique "+i,copies(inverse,p.after)===1,p.label);
    inverse=inverse.replace(p.after,p.before);
  }
  check("complete source inverse equality",inverse===input.old_source);
  const ap=input.delta.audit_patch;
  check("audit forward patch unique",copies(input.old_audit,ap.before)===1);
  check("audit forward equality",input.old_audit.replace(ap.before,ap.after)===input.audit);
  check("audit inverse patch unique",copies(input.audit,ap.after)===1);
  check("audit inverse equality",input.audit.replace(ap.after,ap.before)===input.old_audit);
  check("source size exact +350",hashText(input.source).bytes-hashText(input.old_source).bytes===350);
  check("audit size exact +9",hashText(input.audit).bytes-hashText(input.old_audit).bytes===9);
  check("source import preserved",equal(imports(input.source),imports(input.old_source)));
  check("Foundation only",equal(imports(input.source),["P196.Foundations.LychrelDigitSums"]));
  check("all source options preserved",equal(options(input.source),options(input.old_source)));
  check("all audit options preserved",equal(options(input.audit),options(input.old_audit)));
  check("source axiom commands unchanged",equal(commands(input.source),commands(input.old_source)));
  check("audit axiom commands unchanged",equal(commands(input.audit),commands(input.old_audit)));
  const oldDecl=declarations(input.old_source),newDecl=declarations(input.source);
  check("only new scalar certificate declaration",equal(Object.keys(newDecl).filter(k=>!oldDecl[k]),["tail_scalar_certificate"]));
  check("no removed declaration",Object.keys(oldDecl).every(k=>!!newDecl[k]));
  for(const name of Object.keys(oldDecl)){
    if(name==="tail_scalar"||name==="witness_certificate"||name==="allowed_tail_numeric_realization")continue;
    check("unchanged declaration "+name,oldDecl[name]===newDecl[name]);
  }
  const scalarHeader=block=>block.slice(0,block.indexOf(" := by"));
  check("tail_scalar public-to-caller private type unchanged",scalarHeader(oldDecl.tail_scalar)===scalarHeader(newDecl.tail_scalar));
  check("witness certificate proposition unchanged",scalarHeader(oldDecl.witness_certificate)===scalarHeader(newDecl.witness_certificate));
  check("witness proof differs only explicit predicate unfolding",
    oldDecl.witness_certificate.replace("\n  decide","\n  unfold AllowedTail\n  decide")===newDecl.witness_certificate);
  check("AllowedTail definition exact",oldDecl.AllowedTail===newDecl.AllowedTail);
  check("witnessParameters exact",oldDecl.witnessParameters===newDecl.witnessParameters);
  check("witnessColumns exact",oldDecl.witnessColumns===newDecl.witnessColumns);
  check("new scalar finite quantifiers",newDecl.tail_scalar_certificate.includes("∀ x : Fin 19, ∀ b c : Fin 2, ∀ r : Fin 10,"));
  check("genuine backward carry equation retained",newDecl.tail_scalar_certificate.includes("(x.val + c.val) / 10 = b.val →"));
  check("certificate output exact",newDecl.tail_scalar_certificate.includes("AllowedTail ((x.val + 1) % 10 + b.val)\n        (r.val + (x.val + c.val) % 10)"));
  check("closed certificate uses predicate unfold then kernel decide",newDecl.tail_scalar_certificate.endsWith(":= by\n  unfold AllowedTail\n  decide"));
  check("new finite domain is 760 without enumeration",19*2*2*10===input.delta.scalar_certificate_domain.total_assignments,760);
  check("residue bound is exact natural mod_lt",newDecl.tail_scalar.includes("have hr : (y + (x + 1) / 10) % 10 < 10 :=\n    Nat.mod_lt _ (by decide)"));
  check("Fin instantiation uses original x b c and exact residue",newDecl.tail_scalar.includes("exact tail_scalar_certificate ⟨x, by omega⟩ ⟨b, by omega⟩\n    ⟨c, by omega⟩ ⟨(y + (x + 1) / 10) % 10, hr⟩ hback1"));
  check("arbitrary y has no new bound",scalarHeader(newDecl.tail_scalar)===scalarHeader(oldDecl.tail_scalar)&&!scalarHeader(newDecl.tail_scalar).includes("y ≤"));
  const sp=publics(input.source), oldSp=publics(input.old_source), ae=examples(input.audit);
  check("all four source public theorems found",sp.length===4);
  check("all four expanded audit applications found",ae.length===4);
  check("ordered endpoints unchanged",equal(sp.map(p=>input.prior_outer.module+"."+p.name),input.prior_outer.endpoints));
  const fullPublic={},fullAudit={},typePins=[];
  for(let i=0;i<sp.length;i++){
    const p=sp[i],ep=input.prior_outer.module+"."+p.name;
    fullPublic[ep]=p.type;fullAudit[ep]=ae[i].type;
    check("full type exact "+p.name,p.type===ae[i].type);
    check("full audit endpoint exact "+p.name,ae[i].endpoint===ep);
    check("author recorded full type exact "+p.name,p.type===input.delta.full_public_audit_types[i]);
    check("current source axiom command exact "+p.name,commands(input.source)[i]===ep);
    check("current audit axiom command exact "+p.name,commands(input.audit)[i]===ep);
    const expected=p.name==="allowed_tail_numeric_realization"?oldSp[i].type.replace(ap.before,ap.after):oldSp[i].type;
    check("only equivalent intended existential syntax changes "+p.name,p.type===expected);
    typePins.push({endpoint:ep,argument_count:input.prior_outer.public_argument_counts[ep],source_type:hashText(p.type),expanded_type:hashText(ae[i].type)});
  }
  check("realization proof body byte-identical",oldDecl.allowed_tail_numeric_realization.slice(oldDecl.allowed_tail_numeric_realization.indexOf(" := by"))===newDecl.allowed_tail_numeric_realization.slice(newDecl.allowed_tail_numeric_realization.indexOf(" := by")));
  check("existential syntax source explicit",copies(input.source,"∃ n : Nat, ∃ d e : Nat → Nat,")===1&&!input.source.includes(ap.before));
  check("existential syntax audit explicit",copies(input.audit,"∃ n : Nat, ∃ d e : Nat → Nat,")===1&&!input.audit.includes(ap.before));
  check("unchanged audit proof applications",equal(examples(input.old_audit).map(x=>[x.endpoint,x.arguments]),ae.map(x=>[x.endpoint,x.arguments])));
  check("no hole admitted axiom native decision or unsafe addition",!/^\s*(?:axiom|constant|unsafe)\b|:\s*=\s*(?:sorry|admit)\b|\b(?:sorry|admit|native_decide)\b/m.test(input.source));
  check("no disable linter or resource enlargement",!/\b(?:linter|warningAsError)\b/.test(input.source)&&equal(options(input.source),options(input.old_source)));
  const f=input.failure;
  check("genuine failure run and job retained",f.identity.run_id===51902035587&&f.identity.job_id===160467508243,"saved immutable record only","shared");
  check("failed original exact source hash",f.source_pairs[0].source_sha256===hashText(input.old_source).sha256,undefined,"shared");
  check("failed first compile only",f.stages.length===1&&f.stages[0].name==="01-compile"&&f.stages[0].status==="FAILED",undefined,"shared");
  check("original zero accepted modules",f.accepted.length===0&&f.accepted_module_count===0&&f.accepted_endpoint_count===0,undefined,"shared");
  check("no original object",Object.values(f.stages[0].object_hashes_after).every(x=>x===null)&&f.diagnosis.no_object_created,undefined,"shared");
  check("Global unattempted",f.diagnosis.global_not_attempted===true,undefined,"shared");
  check("all four measured failure sites retained",equal(f.diagnosis.errors.map(x=>x.line),[55,57,132,137]),undefined,"shared");
  check("diagnostic root log once no artifact acquisition",f.original_log_acquisitions===1&&f.original_artifact_payload_acquisitions===0,undefined,"shared");
  check("Global source byte-identical",input.global_source===input.old_global_source,undefined,"global");
  check("Global audit byte-identical",input.global_audit===input.old_global_audit,undefined,"global");
  check("Global import stays exact provider",equal(imports(input.global_source),[input.prior_outer.module]),undefined,"global");
  check("Global source options unchanged",equal(options(input.global_source),options(input.old_global_source)),undefined,"global");
  check("Global audit options unchanged",equal(options(input.global_audit),options(input.old_global_audit)),undefined,"global");
  const gp=publics(input.global_source),ga=examples(input.global_audit),gTypes={},gAudit={},gPins=[];
  check("Global exactly two public endpoints",gp.length===2&&ga.length===2,undefined,"global");
  for(let i=0;i<gp.length;i++){
    const p=gp[i],ep=input.prior_global.module+"."+p.name;
    gTypes[ep]=p.type;gAudit[ep]=ga[i].type;
    check("Global full public and audit exact "+p.name,p.type===ga[i].type,undefined,"global");
    check("Global prior public type exact "+p.name,p.type===input.prior_global.full_public_types[ep],undefined,"global");
    check("Global prior expanded type exact "+p.name,ga[i].type===input.prior_global.full_expanded_types[ep],undefined,"global");
    check("Global FQN audit exact "+p.name,ga[i].endpoint===ep,undefined,"global");
    check("Global FQN source command exact "+p.name,commands(input.global_source)[i]===ep,undefined,"global");
    check("Global FQN audit command exact "+p.name,commands(input.global_audit)[i]===ep,undefined,"global");
    gPins.push({endpoint:ep,argument_count:input.prior_global.public_argument_counts[ep],source_type:hashText(p.type),expanded_type:hashText(ga[i].type)});
  }
  const consumed=input.prior_global.current_supplier.consumed_endpoint;
  check("Global consumed provider full type unchanged",fullPublic[consumed]===input.prior_global.current_supplier.complete_consumed_type,undefined,"global");
  check("Global consumed provider body unchanged",oldDecl.actual196_outer_one_tail_constraints===newDecl.actual196_outer_one_tail_constraints,undefined,"global");
  check("Global exact same row call retained",input.global_source.includes("t d W hc (actual196_outer_one_width t d W hc hzero) hzero"),undefined,"global");
  check("Global does not use modified constructive endpoint",!input.global_source.includes("allowed_tail_numeric_realization"),undefined,"global");
  check("Global no extra hypothesis or import",input.global_source===input.old_global_source,undefined,"global");
  return {
    schema:"p196-r134-outer-one-compile-repair1-static-review-v1",
    checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,
    lane_counts:Object.fromEntries(["outer","global","shared"].map(l=>[l,checks.filter(c=>c.lane===l).length])),
    full_public_types:fullPublic,full_expanded_types:fullAudit,type_pins:typePins,
    global_full_public_types:gTypes,global_full_expanded_types:gAudit,global_type_pins:gPins,
    numerical_census_invocations:0,native_invocations:0,original_byte_validator_invocations:0
  };
}
