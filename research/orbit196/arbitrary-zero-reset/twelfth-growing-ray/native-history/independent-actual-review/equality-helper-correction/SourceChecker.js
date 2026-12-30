function checkA0IndependentEqualityHelperCorrection(I,U){
  const checks=[],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const auth=(w,m)=>{req(w&&typeof w.body==="string",m+" complete text");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,m);checks.push(m+" bytes/Git/SHA");return w.body;};
  req(I.schema==="p196-a0-independent-equality-helper-source-input-v1","Narrow helper source input");
  const inv=JSON.parse(auth(I.inverse,"Complete inverse")),callers=JSON.parse(auth(I.caller_review,"Complete caller inventory"));
  req(inv.source_pairs.length===2&&inv.input_pairs.length===2&&inv.pair_count===4&&inv.position_count===4,"Four complete reversible pairs");
  for(const pair of [...inv.source_pairs,...inv.input_pairs]){
    const before=auth(pair.before,pair.role+" before"),after=auth(pair.after,pair.role+" after");
    req(pair.spans.length===1,pair.role+" one positioned span");
    const s=pair.spans[0];
    req(before.slice(s.offset,s.offset+s.old.length)===s.old,pair.role+" exact old span");
    req(before.slice(0,s.offset)+s.new+before.slice(s.offset+s.old.length)===after,pair.role+" forward reconstruction");
    req(after.slice(s.offset,s.offset+s.new.length)===s.new,pair.role+" exact new span");
    req(after.slice(0,s.offset)+s.old+after.slice(s.offset+s.new.length)===before,pair.role+" inverse reconstruction");
  }
  const full=inv.source_pairs[0],part=inv.source_pairs[1],helper=full.spans[0].new;
  req(full.before.record.computed_git_blob==="f4d03150bd5a92840360de97817559aaa4e5f499","Exact preceding checker");
  req(full.after.record.computed_git_blob===I.selected.checker.computed_git_blob,"Exact candidate checker");
  req(part.spans[0].old===full.spans[0].old&&part.spans[0].new===helper,"Mirrored helper is literal");
  const part2=auth(inv.unchanged_stage_validation_part,"Unchanged complete stage-validation source");
  req(inv.unchanged_stage_validation_part.record.computed_git_blob==="6703aabfc1de2ed9088ef2f910642062cca57925","Unchanged stage-validation identity");
  const join=(a,b)=>a+"\n"+b+"\nfunction reviewA0Consumer25IndependentActual(input,U){return inspectA0IndependentOriginals(prepareA0IndependentReview(input,U));}\n";
  req(join(part.before.body,part2)===full.before.body,"Complete donor source composition");
  req(join(part.after.body,part2)===full.after.body,"Complete selected source composition");
  const found=full.before.body.split("\n").map((source,i)=>({line:i+1,source})).filter(x=>/\beq\(/.test(x.source)&&!x.source.includes("const eq="));
  req(JSON.stringify(found)===JSON.stringify(callers.callers)&&found.length===56,"All 56 original caller lines inspected");
  req(full.after.body.replace(helper,full.spans[0].old)===full.before.body,"Every caller and acceptance predicate outside helper unchanged");
  req(helper.includes("U.parseLosslessJSON(source).value")&&!helper.includes("U.parseLosslessJSON(JSON.stringify(x))"),"Only scalar numeric source is reparsed");
  req(helper.includes('Object.keys(v).length===2')&&helper.includes('parsed[U.NUMBER_TAG]===v[U.NUMBER_TAG]&&parsed.source===source'),"Exact existing-tag kind/source validation");
  req(helper.includes('if(!comparison)return')&&helper.includes(':v;'),"Default canonicalization preserves incoming tag object");
  req(helper.includes('BigInt(m[4]||"0")-BigInt(fraction.length)+BigInt(trailing)')&&!helper.includes('Number(v.source)')&&!helper.includes('10n**'),"Exact coefficient/exponent normalization without rounding or exponent expansion");
  req(helper.includes('Number.isFinite(v)&&!Object.is(v,-0)&&(!Number.isInteger(v)||Number.isSafeInteger(v))'),"Reject nonfinite and unsafe ordinary numeric values");
  req(helper.includes('if(!digits)key=m[1]?"-0":"0";'),"Signed zero remains distinct");
  req(helper.includes('depth<=U.LIMITS.comparison_depth&&++nodes<=U.LIMITS.comparison_nodes')&&helper.includes('source.length<=U.LIMITS.number_token_code_units'),"Existing finite traversal and token bounds");
  req(helper.includes('U.equalLosslessValues(canon(a,true),canon(b,true))'),"Temporary comparison keys remain within equality helper");
  const bm=JSON.parse(inv.input_pairs[1].before.body),am=JSON.parse(inv.input_pairs[1].after.body),recovery=inv.complete_actual_input_recovery;
  req(bm.parts.length===22&&am.parts.length===22&&recovery.shared_parts.length===21,"Complete unchanged ordered part closure");
  req(JSON.stringify(bm.parts.slice(0,21))===JSON.stringify(am.parts.slice(0,21))&&JSON.stringify(am.parts.slice(0,21))===JSON.stringify(recovery.shared_parts),"Twenty-one complete parts reused exactly");
  U.assertIdentity(bm.whole_record,recovery.before.record,"Whole previous input record");U.assertIdentity(am.whole_record,recovery.after.record,"Whole candidate input record");checks.push("Both complete input identities retained");
  U.assertIdentity(bm.parts[21].record,inv.input_pairs[0].before.record,"Prior last part");U.assertIdentity(am.parts[21].record,inv.input_pairs[0].after.record,"Candidate last part");checks.push("Both complete last parts retained");
  req(am.actual_checker.computed_git_blob===I.selected.checker.computed_git_blob&&am.actual_invocations_before===2&&am.candidate_actual_invocations===0&&am.actual_authorization===null,"Candidate input is uninvoked and unapproved");
  const ip=recovery.full_input_span,tail=inv.input_pairs[0],relative=ip.offset-bm.parts[21].char_offset;
  req(tail.before.body.slice(relative,relative+ip.old.length)===ip.old&&tail.before.body.slice(0,relative)+ip.new+tail.before.body.slice(relative+ip.old.length)===tail.after.body,"Whole actual input changes only its source_checker record");
  req(ip.old.includes(full.before.record.computed_git_blob)&&ip.new.includes(full.after.record.computed_git_blob),"Only exact checker identity metadata replaced");
  req(inv.prior_failures.length===2&&inv.prior_failures.every((v,i)=>v.ordinal===i+1),"Both failed actual attempts preserved");
  for(const p of inv.prior_failures){
    const error=JSON.parse(auth(p.error,"Actual error "+p.ordinal));
    auth(p.intent,"Actual intent "+p.ordinal);auth(p.input_manifest,"Complete prior input manifest "+p.ordinal);
    req(error.status==="ERROR","Prior actual "+p.ordinal+" remains failed");
  }
  req(inv.prior_failures[0].error.record.computed_git_blob==="8a09c71d17e2cfbfeab50b833916b362ff850857"&&inv.prior_failures[1].error.record.computed_git_blob==="cee61c968481b406a4a6ea79bbc08c917d068a83","Exact two error identities");
  const beforeExamples=JSON.stringify(I.original_examples),parsed={};
  for(const [member,w]of Object.entries(I.original_examples))parsed[member]=U.parseLosslessJSON(auth(w,"Saved numeric example "+member)).value;
  const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x),own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const isolated=Function("U","obj","own","ok",helper+";return {canon,eq};")(U,obj,own,(v,m)=>req(v,"Isolated helper: "+m));
  const parent=parsed["a0-consumer25-parent-validation.json"],epoch=Object.values(parent.restored_context_epoch)[0];
  const tagged=Object.values(epoch).filter(v=>obj(v)&&own(v,U.NUMBER_TAG));
  req(tagged.length>0,"Genuine epoch supplies exact tagged integers");
  for(const t of tagged)req(isolated.canon(t)===t,"Default helper preserves genuine numeric tag reference and source");
  isolated.eq(epoch,epoch,"genuine complete epoch comparison");
  const names=["01_compile_consumer","02_full13_full12_audit","03_default_official_replay"],token=v=>typeof v==="number"?String(v):v.source;
  for(const name of names){
    const start=parsed["stages/"+name+"/started.json"],process=parsed["stages/"+name+"/process-result.json"];
    isolated.eq(start.active_stop_headroom_seconds,isolated.canon(0.2),"genuine headroom "+name);
    isolated.eq(start.rss_sample_interval_seconds,isolated.canon(0.05),"genuine sample interval "+name);
    const before=Number(token(start.aggregate_active_seconds_before)),remaining=180-before;
    isolated.eq(start.overall_remaining_seconds,isolated.canon(remaining),"existing remaining numeric caller "+name);
    isolated.eq(start.timeout_seconds,isolated.canon(Math.min(remaining-0.2,180)),"existing timeout numeric caller "+name);
    isolated.eq(process.aggregate_active_seconds,isolated.canon(before+Number(token(process.active_seconds))),"existing cumulative numeric caller "+name);
  }
  isolated.eq(parsed["stages/01_compile_consumer/started.json"].aggregate_active_seconds_before,0,"genuine tagged 0.0 versus authored 0");
  isolated.eq(parsed["stages/01_compile_consumer/started.json"].overall_remaining_seconds,180,"genuine tagged 180.0 versus computed 180");
  req(JSON.stringify(I.original_examples)===beforeExamples,"All original example bodies remain literal");
  req(inv.invocation_accounting.earlier_independent_actual_failures===2&&inv.invocation_accounting.selected_actual_invocations===0,"Actual invocation history remains two failures and candidate zero");
  return {schema:"p196-a0-independent-equality-helper-source-checks-v1",status:"PASS",selected:I.selected,checks,check_count:checks.length,
    isolated_helper_validation:"Only the replacement helper was evaluated on exact saved epoch/number values and already-authored caller operands. No complete actual checker or source preparation entry was invoked.",
    prior_actual_failures:2,candidate_actual_invocations:0,root_reader_reinvocations:0,decoder_invocations:0,native_calls:0,original_provider_requests:0};
}
