"use strict";
function buildParser(B,N,H){
 const old=JSON.parse(B.staticText),S=JSON.parse(B.staticText),frames=[];let code=B.parserText;
 function rep(a,b,label){const i=code.indexOf(a);if(i<0||code.indexOf(a,i+a.length)>=0)throw Error("nonunique "+label);frames.push({label,position_utf16:i,before:a,after:b,count:1});code=code.slice(0,i)+b+code.slice(i+a.length);}
 function all(a,b,label){const count=code.split(a).length-1;if(!count)throw Error("missing "+label);const positions=[];let out="",tail=code;while(tail.includes(a)){const i=tail.indexOf(a);out+=tail.slice(0,i);positions.push(out.length);out+=b;tail=tail.slice(i+a.length);}code=out+tail;frames.push({label,before:a,after:b,count,positions_after:positions});}
 const scope=JSON.parse(N.scopeText),types=JSON.parse(N.fullTypeText);
 if(!/^[a-f0-9]{40}$/.test(N.sourceCore)||scope.targets.length!==2||scope.new_module_count!==2||scope.new_endpoint_count!==8||scope.new_native_stages!==6||scope.old_module_count!==141||types.new_module_count!==2||types.new_endpoint_count!==8)throw Error("actual fixed2/8/6/141");
 const stem="p196-next-two-one-six-two-eight-union141",counts={modules:2,endpoints:8,native_stages:6,retained_providers:141,prospective_modules:143};
 Object.assign(S,{schema:stem+"-parser-static-v1",source_core:N.sourceCore,source_prefix:N.sourcePrefix,controller_pin:H(N.controllerText),scope_template:scope,fullTypes:types,fixed_counts:counts,expected_workflow_name:N.workflowName,expected_step_names:N.stepNames});
 const staticText=JSON.stringify(S,null,2)+"\n",staticPin=H(staticText),generic=code.slice(0,25151);
 if(H(generic).sha256!=="5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5")throw Error("literal generic");
 rep("Fixed eight selected actual196 history modules / union141 wrapper.","Fixed two remaining one-six and two-eight modules / union141 wrapper.","description");
 all("NEXT_EIGHT_SELECTED_HISTORY","NEXT_TWO_ONE_SIX_TWO_EIGHT","constants");
 all("verifyNextEightSelectedHistoryNativeTranscript","verifyNextTwoOneSixTwoEightNativeTranscript","wrapper");
 all("p196-next-eight-selected-history-union141",stem,"schemas");
 rep(JSON.stringify(H(B.staticText)),JSON.stringify(staticPin),"static pin");
 const lit=o=>"{"+Object.entries(o).map(([k,v])=>k+":"+v).join(",")+"}";
 rep(lit(old.fixed_counts),lit(counts),"counts");
 rep('fixed.source_core === "'+old.source_core+'"','fixed.source_core === "'+N.sourceCore+'"',"runtime source");
 rep("base.verified_accepted_modules.length === 8 && base.native_stage_count === 24","base.verified_accepted_modules.length === 2 && base.native_stage_count === 6","full success");
 rep("all_selected_modules_admitted:valid && accepted.length === 8","all_selected_modules_admitted:valid && accepted.length === 2","all admission");
 let inverse=code;for(const f of [...frames].reverse()){const positions=f.positions_after||[f.position_utf16];for(const i of [...positions].reverse()){if(inverse.slice(i,i+f.after.length)!==f.after)throw Error("inverse");inverse=inverse.slice(0,i)+f.before+inverse.slice(i+f.after.length);}}
 if(inverse!==B.parserText||code.slice(0,25151)!==generic)throw Error("source boundary");
 return{parserText:code,staticText,frames,parser_pin:H(code),static_pin:staticPin,generic_pin:H(generic),baseline_parser_pin:H(B.parserText),baseline_static_pin:H(B.staticText)};
}
module.exports={buildParser};
