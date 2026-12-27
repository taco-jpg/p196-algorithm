"use strict";
function verifyRemainingFiveAuthoredWrapperParserCorrection(input,U){
 const checks=[],ok=(label,condition)=>{if(!condition)throw Error(label);checks.push({label,status:"PASS"});};
 const ident=body=>U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const exact=(entry,label)=>{ok(label+" whole identity",eq(ident(entry.body),pin(entry.record)));return JSON.parse(entry.body);};
 const inv=exact(input.inverse,"complete narrow inverse"),oldIndex=exact(input.old_index,"old author index");
 exact(input.historical_full_construction,"whole historical construction inverse");
 exact(input.old_source_checks,"unchanged historical126 checks");
 ok("old source checker kept exact",eq(ident(input.old_source_checker.body),pin(input.old_source_checker.record)));
 const template=exact(input.unchanged_template,"unchanged NULL template"),contract=exact(input.unchanged_output_contract,"unchanged output contract");
 ok("unchanged utility",eq(ident(input.utility.body),pin(input.utility.record))&&input.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 ok("old f4a0 preserved",inv.source_pair.before.record.computed_git_blob==="f4a0cf8f302401eff41a40b6c89641f35304584d");
 ok("old9bc complete body preserved",inv.old_author_index.body===input.old_index.body&&input.old_index.record.computed_git_blob==="9bc3e27f686dcb88ac8a3a6bc548b01cfdb0c32e");
 ok("one whole pair one position",inv.pair_count===1&&inv.stage_count===1&&inv.position_count===1&&inv.stages.length===1);
 const before=inv.source_pair.before.body,after=inv.source_pair.after.body,e=inv.stages[0];
 ok("old source whole identity",eq(ident(before),pin(inv.source_pair.before.record)));
 ok("new source whole identity",eq(ident(after),pin(inv.source_pair.after.record)));
 ok("literal original site",e.before==='    historical[name]=hashText(item.body,item.record,"Historical340 "+name).value;');
 ok("positioned forward",e.offset_units==="UTF16"&&before.slice(e.offset,e.offset+e.before.length)===e.before&&before.slice(0,e.offset)+e.after+before.slice(e.offset+e.before.length)===after);
 ok("positioned reverse",after.slice(e.offset,e.offset+e.after.length)===e.after&&after.slice(0,e.offset)+e.before+after.slice(e.offset+e.after.length)===before);
 const expected='    if(name==="root"||name==="peer"){\n      require(typeof item.body==="string","Missing pinned authored Historical340 "+name);\n      U.assertIdentity(U.rawIdentity(U.utf8Encode(item.body,U.LIMITS.logical_record_bytes)),pin(item.record),"Historical340 "+name);\n      historical[name]=JSON.parse(item.body);\n    } else {\n      historical[name]=hashText(item.body,item.record,"Historical340 "+name).value;\n    }';
 ok("only exact authored report names branch",e.after===expected);
 ok("ordinary parser follows complete byte authentication",e.after.indexOf("U.assertIdentity(")<e.after.indexOf("JSON.parse(item.body)")&&e.after.includes("U.rawIdentity(U.utf8Encode(item.body,U.LIMITS.logical_record_bytes))"));
 const hashText=s=>s.slice(s.indexOf("  const hashText = "),s.indexOf("  const numericLexeme = "));
 ok("original lossless helper unchanged",hashText(before)===hashText(after)&&hashText(after).includes("return U.parseLosslessJSON(body);"));
 ok("current verifier remainder unchanged",before.slice(e.offset+e.before.length)===after.slice(e.offset+e.after.length));
 ok("only two authored reports ordinary parsing",after.split("JSON.parse(item.body)").length-before.split("JSON.parse(item.body)").length===1);
 const scope=U.parseLosslessJSON(template.fixed_scope.body).value;
 const originals=template.historical_accepted340_originals;
 ok("fixed scope and seven selected history names",scope.schema==="p196-original18-remaining5-after340-native-spec-v1"&&eq(Object.keys(originals).sort(),["attempt","audit","compile","failed_process","peer","replay","root"]));
 const decoded={};
 for(const [name,item]of Object.entries(originals)){
   ok("historical exact bytes "+name,eq(ident(item.body),pin(item.record))&&eq(pin(item.record),pin(scope.accepted340.originals[name])));
   if(name==="root"||name==="peer"){
     ok("pinned authored selector "+name,item.record.computed_git_blob===input.exact_authored_reports[name==="root"?0:1]);
     let rejected=false;try{U.parseLosslessJSON(item.body);}catch(error){rejected=String(error.message).includes("reserved lossless number tag");}
     ok("genuine authored tags explain original parser rejection "+name,rejected&&item.body.includes(U.NUMBER_TAG));
     decoded[name]=JSON.parse(item.body);
     ok("authored report roundtrip structure "+name,decoded[name]&&typeof decoded[name]==="object"&&JSON.stringify(decoded[name]).includes(U.NUMBER_TAG));
   }else{
     decoded[name]=U.parseLosslessJSON(item.body).value;
     ok("genuine original retains lossless parse "+name,decoded[name]&&typeof decoded[name]==="object"&&!item.body.includes(U.NUMBER_TAG));
   }
 }
 ok("existing Root admission only",decoded.root.status==="ROOT_SCOPED_ONE_MODULE_FULL18_NATIVE_ACCEPTANCE"&&decoded.root.full_six_accepted===false&&decoded.root.remaining_five_accepted===false);
 ok("existing peer admission only",decoded.peer.status==="PASS_SCOPED_ONE_MODULE_FULL18_NATIVE_ORIGINAL_REVIEW"&&decoded.peer.conclusion.full_six_acceptance===false);
 ok("historical failed batch remains failure",decoded.attempt.status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE"&&decoded.attempt.last_started_stage==="04-compile");
 ok("template full19 external fields remain NULL",Object.keys(template.external_expected).length===19&&Object.values(template.external_expected).every(v=>v===null)&&Object.keys(template.raw_files).length===0);
 ok("scope remains five-seven96-fifteen",oldIndex.scope.modules===5&&oldIndex.scope.public_endpoints===7&&oldIndex.scope.explicit_arguments===96&&oldIndex.scope.native_stages===15&&oldIndex.scope.native_success_raw_files===106&&oldIndex.scope.separate_host_binding_originals===2);
 ok("prior debit unchanged",scope.retry_budget.aggregate_debit.wall_seconds===221&&scope.retry_budget.aggregate_debit.cpu_seconds===202&&scope.retry_budget.cumulative_native_group_caps.wall_seconds===1200&&scope.retry_budget.cumulative_native_group_caps.cpu_seconds===1200);
 ok("template and contract pointers literal",eq(inv.unchanged.template,pin(input.unchanged_template.record))&&eq(inv.unchanged.contract,pin(input.unchanged_output_contract.record)));
 ok("old126 unchanged history not rerun",oldIndex.source_checks===126&&input.old_source_checks.record.computed_git_blob==="8323255a9579005b2f583ff08732dfea10cb9028"&&input.operations.old_source_suite_reruns===0);
 ok("no current actual fixture or native/provider action",Object.values(input.operations).every(v=>v===0)&&inv.actual_verifier_invocations===0&&inv.synthetic_current_fixtures===0);
 return{schema:"p196-remaining5-authored-wrapper-parser-source-checks-v1",status:"PASS_NARROW_SOURCE_ONLY_PINNED_AUTHORED_REPORT_PARSER",
 check_count:checks.length,checks,selected_verifier:inv.source_pair.after.record,unchanged_template:input.unchanged_template.record,unchanged_contract:input.unchanged_output_contract.record,
 history:{old_verifier:inv.source_pair.before.record,old_index:input.old_index.record,old_source_checks:input.old_source_checks.record},
 historical_texts_parsed:7,authored_wrapper_JSON_parse:2,genuine_historical_lossless_parse:5,
 current_actual_verifier_invocations:0,current_synthetic_fixtures:0,operations:input.operations};
}
