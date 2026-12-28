function reviewA0ExactNumericEqualitySource(I,U){
  const checks=[],ok=(p,m)=>{if(!p)throw Error(m);checks.push(m);};
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const whole=(w,label)=>{
    ok(w&&typeof w.body==="string"&&w.record&&typeof w.record==="object",label+" complete wrapper");
    const r=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));
    U.assertIdentity(r,w.record,label);ok(true,label+" complete UTF8/Git/SHA identity");
    return r;
  };
  ok(I.schema==="p196-a0-exact-numeric-equality-independent-source-input-v1","Focused source input schema");
  whole(I.utility,"Literal byte/lossless utility");
  ok(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Closed utility pin");
  const old=I.source_pairs.find(p=>p.role==="checker"),mirror=I.source_pairs.find(p=>p.role==="part1");
  ok(I.source_pairs.length===2&&old&&mirror,"Whole checker and one mirrored standalone source");
  for(const pair of I.source_pairs){
    whole(pair.before,pair.role+" before");whole(pair.after,pair.role+" after");
    ok(pair.spans.length===1,pair.role+" one positioned helper replacement");
    const s=pair.spans[0];
    ok(Number.isSafeInteger(s.offset)&&s.offset>=0&&s.before.length>0&&s.after.length>0,pair.role+" bounded exact span");
    ok(pair.before.body.slice(s.offset,s.offset+s.before.length)===s.before,pair.role+" exact before span");
    const forward=pair.before.body.slice(0,s.offset)+s.after+pair.before.body.slice(s.offset+s.before.length);
    ok(forward===pair.after.body,pair.role+" entire forward replacement");
    ok(pair.after.body.slice(s.offset,s.offset+s.after.length)===s.after,pair.role+" exact after span");
    const reverse=pair.after.body.slice(0,s.offset)+s.before+pair.after.body.slice(s.offset+s.after.length);
    ok(reverse===pair.before.body,pair.role+" entire inverse replacement");
  }
  ok(old.before.record.computed_git_blob==="f4d03150bd5a92840360de97817559aaa4e5f499","Second-attempt checker preserved");
  ok(old.after.record.computed_git_blob==="9f7dc4c33e69b3b8ea7dc55c6c9588fa64daf34e","Selected exact equality successor");
  ok(mirror.before.record.computed_git_blob==="e7006f5f112aa2e41002bcc74f5e25456dc9a8df","Prior standalone part preserved");
  ok(mirror.after.record.computed_git_blob==="fd1b88e38d518f2b5658b106526f3df56ea1770a","Selected standalone part");
  ok(old.before.body.startsWith(mirror.before.body)&&old.after.body.startsWith(mirror.after.body),"Standalone part exactly matches whole source prefix");
  ok(equal(old.spans,mirror.spans),"Whole source and mirrored part use the identical single span");
  const s=old.spans[0],H=s.after,B=old.before.body,A=old.after.body;
  ok(s.offset===933,"Exact original helper position");
  ok(s.before==="  const canon=x=>U.parseLosslessJSON(JSON.stringify(x)).value;\n  const eq=(a,b,m)=>ok(U.equalLosslessValues(canon(a),canon(b)),m);","Complete prior two-line helper retained");
  ok(B.split(s.before).length===2&&A.split(H).length===2,"Unique before and after helper spans");
  ok(B.slice(0,s.offset)===A.slice(0,s.offset),"All fixed roles and check setup unchanged");
  ok(B.slice(s.offset+s.before.length)===A.slice(s.offset+H.length),"Every original admission predicate, caller and output suffix unchanged");
  const fragments=[
    ["default preserves tag mode","const canon=(x,comparison=false)=>{"],
    ["finite ordinary numeric guard",'Number.isFinite(v)&&!Object.is(v,-0)&&(!Number.isInteger(v)||Number.isSafeInteger(v))'],
    ["ordinary number uses existing JSON spelling","source=JSON.stringify(v);"],
    ["complete two-key tag",'Object.keys(v).length===2&&own(v,U.NUMBER_TAG)&&own(v,"source")&&typeof v.source==="string"'],
    ["tag token alone is parsed","const parsed=U.parseLosslessJSON(source).value;"],
    ["tag kind and source authenticate","obj(parsed)&&parsed[U.NUMBER_TAG]===v[U.NUMBER_TAG]&&parsed.source===source"],
    ["default returns existing tag unchanged",'if(!comparison)return typeof v==="number"&&!Number.isSafeInteger(v)?U.parseLosslessJSON(source).value:v;'],
    ["exact bounded decimal grammar","const m=/^(-?)(0|[1-9][0-9]*)(?:\\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?$/.exec(source);"],
    ["original token-length bound","source.length<=U.LIMITS.number_token_code_units"],
    ["leading zero removal only","digits=(m[2]+fraction).replace(/^0+/,\"\")"],
    ["signed zero retained",'if(!digits)key=m[1]?"-0":"0";'],
    ["trailing zero count","const trailing=/0*$/.exec(digits)[0].length;"],
    ["nonzero coefficient normalization","const coefficient=trailing?digits.slice(0,-trailing):digits;"],
    ["exact exponent arithmetic","const exponent=BigInt(m[4]||\"0\")-BigInt(fraction.length)+BigInt(trailing);"],
    ["unique signed coefficient/exponent key",'key=m[1]+coefficient+"e"+exponent.toString();'],
    ["comparison-only representation",'return {[U.NUMBER_TAG]:"comparison-only-exact-decimal",source:key};'],
    ["existing traversal bounds","depth<=U.LIMITS.comparison_depth&&++nodes<=U.LIMITS.comparison_nodes"],
    ["JSON prototypes only","[Object.prototype,null].includes(Object.getPrototypeOf(v))"],
    ["dense arrays",'need(own(v,i),"dense JSON array")'],
    ["new object tree without original assignment","return Object.fromEntries(Object.entries(v).map(([k,value])=>[k,visit(value,depth+1)]));"],
    ["comparison mode confined to both equality operands","const eq=(a,b,m)=>ok(U.equalLosslessValues(canon(a,true),canon(b,true)),m);"]
  ];
  for(const [label,fragment] of fragments)ok(H.includes(fragment),"Helper "+label);
  ok(!/\b(?:Number|parseInt|parseFloat)\s*\(/.test(H),"No original numeric token converted to binary64");
  ok(!/\b(?:Math\.(?:round|floor|ceil)|eval|Function)\s*\(/.test(H),"No rounding or dynamic execution inside helper");
  ok(!/\*\*/.test(H),"No exponentiation of unbounded original exponents");
  ok(!H.includes("JSON.stringify(x)")&&!H.includes("JSON.stringify(v.source)"),"No whole tagged-tree serialization into reserved source JSON");
  ok(!/(?:\bv\s*\[.+?\]|\bv\.(?:source|\w+))\s*=(?!=)/.test(H),"No assignment into an original numeric value");
  const callerLines=x=>x.split("\n").filter(l=>/\bcanon\(/.test(l)&&!l.includes("const eq="));
  ok(equal(callerLines(B),callerLines(A))&&callerLines(A).length===5&&(callerLines(A).join("\n").match(/\bcanon\(/g)||[]).length===6,"All six default-canon calls across five lines remain literal");
  const numericStart=B.indexOf("  const token=x=>{"),numericEnd=B.indexOf("  const context=",numericStart);
  ok(numericStart>=0&&numericEnd>numericStart,"Existing numeric/epoch helper block located");
  ok(A.includes(B.slice(numericStart,numericEnd)),"Original rational bounds and complete epoch checks remain literal");
  const separateToken="U.utf8Encode(sb[name].body)";
  ok(A.includes(separateToken)&&!A.includes("U.decodeCanonicalBase64(sb[name].base64)"),"Closed separate-original UTF8 correction preserved");
  ok(A.includes("U.decodeCanonicalBase64"),"Native original canonical base64 machinery retained by exact suffix");
  const u=I.utility.body;
  ok(u.includes("function equalLosslessValues(a,b)")&&u.includes("const kx=Object.keys(x).sort(),ky=Object.keys(y).sort()"),"Utility compares exact structural tagged keys");
  ok(u.includes('if(!Object.is(x,y))return false;'),"Utility compares final key strings literally");
  ok(u.includes('reserved lossless number tag in source JSON'),"Raw source JSON reserved-tag rejection remains closed");
  ok(u.includes("const source=context.source,kind=numberKind(source);"),"Utility tags preserve complete original numeric lexemes");
  ok(!H.includes('U.parseLosslessJSON(JSON.stringify('),"New helper never reparses an existing tag object as raw source JSON");
  new Function(A);ok(true,"Selected checker syntax parses without entry/helper invocation");
  new Function(mirror.after.body);ok(true,"Standalone part syntax parses without entry/helper invocation");
  for(const [name,w] of Object.entries(I.failed_actual_history))whole(w,"Saved actual history "+name);
  const first=JSON.parse(I.failed_actual_history.first_error.body),second=JSON.parse(I.failed_actual_history.second_error.body),intent=JSON.parse(I.failed_actual_history.second_intent.body);
  ok(first.error==="Error: P196RawDataBytes: base64 string required"&&first.independent_actual_invocations===1,"First actual representation failure retained");
  ok(second.error==="Error: P196RawDataBytes: reserved lossless number tag in source JSON","Second actual reserved-tag failure retained");
  ok(second.checker.computed_git_blob===old.before.record.computed_git_blob,"Second failure selects exact donor");
  ok(second.prior_independent_failed_actual_invocations===1&&second.corrected_actual_invocations===1&&second.total_independent_actual_invocations===2,"Both actual attempts retained with honest total two");
  ok(intent.selected_checker.computed_git_blob===old.before.record.computed_git_blob&&intent.authorized_corrected_invocations===1,"Second saved intent remains prior one-call authorization");
  for(const key of ["root_reader_reinvocations","decoder_invocations","native_calls","original_provider_requests"])ok(first[key]===0&&second[key]===0,"Historical "+key+" unchanged");
  ok(I.operation_ledger.selected_actual_invocations===0&&I.operation_ledger.selected_helper_invocations===0,"New selected actual/helper remains uninvoked");
  for(const key of ["old_gate_invocations","decoder_invocations","native_calls","fixture_invocations","original_provider_requests"])ok(I.operation_ledger[key]===0,"This peer "+key+" zero");
  whole(I.author_inverse,"Complete author inverse");
  whole(I.caller_review,"Complete author caller review");
  const F=JSON.parse(I.author_inverse.body);
  ok(F.schema==="p196-a0-independent-equality-helper-complete-source-input-inverse-v1"&&F.pair_count===4&&F.position_count===4,"Complete new four-pair/four-position inverse schema");
  ok(F.source_pairs.length===2&&F.input_pairs.length===2,"Two source pairs and two input-metadata pairs");
  for(const p of F.source_pairs.concat(F.input_pairs)){
    whole(p.before,p.role+" inverse before");whole(p.after,p.role+" inverse after");
    ok(p.spans.length===1,p.role+" one complete positioned span");
    const q=p.spans[0];
    ok(Number.isSafeInteger(q.offset)&&q.offset>=0&&typeof q.old==="string"&&typeof q.new==="string",p.role+" source inverse span shape");
    ok(p.before.body.slice(q.offset,q.offset+q.old.length)===q.old,p.role+" original inverse substring");
    ok(p.before.body.slice(0,q.offset)+q.new+p.before.body.slice(q.offset+q.old.length)===p.after.body,p.role+" full forward inverse reproduction");
    ok(p.after.body.slice(q.offset,q.offset+q.new.length)===q.new,p.role+" selected inverse substring");
    ok(p.after.body.slice(0,q.offset)+q.old+p.after.body.slice(q.offset+q.new.length)===p.before.body,p.role+" full reverse inverse reproduction");
  }
  for(const p of I.source_pairs){
    const f=F.source_pairs.find(x=>x.role===p.role);
    ok(f&&f.before.body===p.before.body&&f.after.body===p.after.body,p.role+" complete inverse-to-independent-source join");
    ok(equal(f.spans.map(x=>({offset:x.offset,before:x.old,after:x.new})),p.spans),p.role+" exact independent span projection");
  }
  whole(F.unchanged_stage_validation_part,"Unchanged complete original validation source part");
  ok(A.includes(F.unchanged_stage_validation_part.body)&&B.includes(F.unchanged_stage_validation_part.body),"Whole original-validation part byte-identical");
  whole(F.unchanged_input_loader,"Unchanged whole actual-input loader");
  ok(F.unchanged_input_loader.record.computed_git_blob==="421adce4dd478354534251765f841f464ef0be8d","No actual-input loader adaptation");
  ok(F.invocation_accounting.earlier_independent_actual_failures===2&&F.invocation_accounting.selected_actual_invocations===0&&F.candidate_authorization===null,"Complete inverse preserves two failures and uninvoked candidate");
  const caller=JSON.parse(I.caller_review.body);
  ok(caller.inspected_caller_lines===56&&caller.callers.length===56,"Complete existing equality-caller inventory");
  for(const row of caller.callers)ok(B.includes(row.source)&&A.includes(row.source),"Unchanged equality caller from donor line "+row.line);
  ok(caller.direct_canon_calls.length===5&&equal(caller.direct_canon_calls.map(x=>x.source),callerLines(A)),"Direct canon inventory matches all existing calls");
  const examples=I.original_examples;
  ok(Object.keys(examples).length===7,"Only seven saved original numeric examples supplied");
  for(const [name,w]of Object.entries(examples))whole(w,"Saved source-review numeric example "+name);
  const started=U.parseLosslessJSON(examples["stages/01_compile_consumer/started.json"].body).value;
  ok(started.aggregate_active_seconds_before?.source==="0.0","Genuine initial active token is 0.0");
  ok(started.overall_remaining_seconds?.source==="180.0","Genuine first remaining token is 180.0");
  ok(started.active_stop_headroom_seconds?.source==="0.2"&&started.rss_sample_interval_seconds?.source==="0.05","Genuine fractional constants stay exact source tokens");
  const parent=U.parseLosslessJSON(examples["a0-consumer25-parent-validation.json"].body);
  ok(parent.number_tokens.some(x=>x.kind==="unsafe-integer"),"Genuine epochs include exact unsafe-integer tags");
  ok(caller.observed_numeric_forms[0].active_before.source==="0.0"&&caller.observed_numeric_forms[0].remaining.source==="180.0","Author caller observations join the authenticated original tokens");

  whole(I.actual_input_transition.manifest_before,"Prior complete part manifest");
  whole(I.actual_input_transition.manifest_after,"Selected complete part manifest");
  whole(I.actual_input_transition.tail_before,"Prior final input part");
  whole(I.actual_input_transition.tail_after,"Selected final input part");
  const T=I.actual_input_transition,mb=JSON.parse(T.manifest_before.body),ma=JSON.parse(T.manifest_after.body);
  ok(T.manifest_before.record.computed_git_blob==="59b7f930985b2a8240021ad31a48a8cdfced9f12","Second actual input manifest preserved");
  ok(T.manifest_after.record.computed_git_blob==="a459adddcb2eaa1e0194fb5c3654c0a0b86b5ade","Selected new input manifest");
  ok(mb.parts.length===22&&ma.parts.length===22,"Complete 22-part layout retained");
  for(let i=0;i<21;i++)ok(equal(mb.parts[i],ma.parts[i]),"Unchanged original input part descriptor "+i);
  for(const k of ["index","char_offset","byte_offset","characters"])ok(mb.parts[21][k]===ma.parts[21][k],"Final part "+k+" unchanged");
  U.assertIdentity(T.tail_before.record,mb.parts[21].record,"Before tail manifest");ok(true,"Before final part exact manifest join");
  U.assertIdentity(T.tail_after.record,ma.parts[21].record,"After tail manifest");ok(true,"After final part exact manifest join");
  ok(mb.whole_blob_uploaded===false&&ma.whole_blob_uploaded===false,"Both whole inputs remain assembly-only");
  ok(mb.whole_characters===ma.whole_characters&&mb.whole_record.bytes===ma.whole_record.bytes,"Whole actual input length preserved");
  ok(equal(mb.loader,ma.loader)&&mb.entry===ma.entry&&equal(mb.execution,ma.execution),"Loader/entry/genuine execution unchanged");
  ok(mb.actual_checker.computed_git_blob===old.before.record.computed_git_blob&&ma.actual_checker.computed_git_blob===old.after.record.computed_git_blob,"Only selected actual source role advances");
  ok(ma.actual_invocations_before===2&&ma.previous_actual_failures===2&&ma.candidate_actual_invocations===0&&ma.actual_authorization===null,"New actual manifest retains two failures and no current authorization");
  ok(ma.preceding_input_manifest.computed_git_blob===T.manifest_before.record.computed_git_blob&&ma.prior_failed_inputs.length===2,"New manifest preserves both prior input/error/intent routes");
  for(let n=0;n<2;n++){
    const p=ma.prior_failed_inputs[n],f=F.prior_failures[n];
    ok(p.ordinal===n+1&&p.error.computed_git_blob===f.error.record.computed_git_blob&&p.intent.computed_git_blob===f.intent.record.computed_git_blob,"Prior actual history manifest join "+(n+1));
  }

  const checkerBlock=r=>'"source_checker": '+JSON.stringify(r,null,2).replace(/\n/g,"\n  ");
  const priorBlock=checkerBlock(old.before.record),nextBlock=checkerBlock(old.after.record);
  ok(T.tail_before.body.split(priorBlock).length===2&&T.tail_after.body.split(nextBlock).length===2,"One exact checker-metadata block in each final part");
  ok(T.tail_before.body.replace(priorBlock,nextBlock)===T.tail_after.body,"Complete input-tail change is only source_checker metadata");
  ok(T.tail_before.body.length===T.tail_after.body.length,"No original bytes inserted, removed or retimed");
  ok(I.author_inverse.body.includes(old.before.record.computed_git_blob)&&I.author_inverse.body.includes(old.after.record.computed_git_blob)&&I.author_inverse.body.includes(mirror.after.record.computed_git_blob),"Complete inverse retains all selected source identities");
  ok(I.mathematical_certificate.nonzero_formula==="sign * C * 10^(e-f+t)"&&I.mathematical_certificate.zero_keys.join(",")==="0,-0","Reviewed exact coefficient/exponent and signed-zero invariants recorded");
  ok(I.mathematical_certificate.ordinary_number_scope==="Existing JSON.stringify spelling only; no recovery of preexisting binary64 precision.","Ordinary-number qualification explicit");
  return {
    schema:"p196-a0-exact-numeric-equality-independent-source-checks-v1",
    status:"PASS_SOURCE_ONLY_EXACT_NUMERIC_COMPARISON_NO_ACTUAL_ADMISSION",
    selected_checker:old.after.record,selected_part:mirror.after.record,
    inverse:I.author_inverse.record,selected_actual_input_manifest:T.manifest_after.record,
    helper_source_spans:1,mirrored_source_spans:1,
    preserved_prior_actual_invocations:2,selected_actual_invocations:0,
    findings:I.mathematical_certificate,
    operation_ledger:I.operation_ledger,checks,check_count:checks.length
  };
}
