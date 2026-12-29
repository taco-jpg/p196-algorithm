"use strict";
function buildParser(B,N,H){
 const S=JSON.parse(B.staticText),frames=[];let code=B.parserText;
 function replace(before,after,label){const pos=code.indexOf(before);if(pos<0||code.indexOf(before,pos+before.length)>=0)throw Error("unique parser frame "+label);frames.push({label,position_utf16:pos,before,after,count:1});code=code.slice(0,pos)+after+code.slice(pos+before.length);}
 function all(before,after,label){const count=code.split(before).length-1;if(!count)throw Error("missing parser frame "+label);const positions=[];let out="",tail=code;while(tail.includes(before)){const i=tail.indexOf(before);out+=tail.slice(0,i);positions.push(out.length);out+=after;tail=tail.slice(i+before.length);}out+=tail;frames.push({label,before,after,count,positions_after:positions});code=out;}
 if(!/^[a-f0-9]{40}$/.test(N.sourceCore))throw Error("actual current runtime core required");
 const scope=JSON.parse(N.scopeText),full=JSON.parse(N.fullTypeText);
 if(scope.targets.length!==8||scope.new_module_count!==8||scope.new_endpoint_count!==19||scope.new_native_stages!==24||scope.old_module_count!==141||full.new_module_count!==8||full.new_endpoint_count!==19)throw Error("fixed8/19/24/141");
 S.schema="p196-next-eight-selected-history-union141-parser-static-v1";
 S.source_core=N.sourceCore;S.source_prefix=N.sourcePrefix;S.controller_pin=H(N.controllerText);S.scope_template=scope;S.fullTypes=full;
 S.fixed_counts={modules:8,endpoints:19,native_stages:24,retained_providers:141,prospective_modules:149};
 S.expected_workflow_name=N.workflowName;S.expected_step_names=N.stepNames;
 const staticText=JSON.stringify(S,null,2)+"\n",staticPin=H(staticText),oldStatic=H(B.staticText);
 const generic=code.slice(0,25151);if(H(generic).sha256!=="5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5")throw Error("literal generic parser boundary");
 replace("Fixed six remaining low/high return modules / union141 wrapper.","Fixed eight selected actual196 history modules / union141 wrapper.","description");
 all("NEXT_SIX_LOW_HIGH_RETURN","NEXT_EIGHT_SELECTED_HISTORY","constant names");
 all("verifyNextSixLowHighReturnNativeTranscript","verifyNextEightSelectedHistoryNativeTranscript","wrapper name");
 all("p196-next-six-low-high-return-union141","p196-next-eight-selected-history-union141","current schemas");
 replace(JSON.stringify(oldStatic),JSON.stringify(staticPin),"complete current static pin");
 replace("{modules:6,endpoints:15,native_stages:18,retained_providers:141,prospective_modules:147}","{modules:8,endpoints:19,native_stages:24,retained_providers:141,prospective_modules:149}","fixed current counts");
 replace('fixed.source_core === "3522995eb1e6e83402eb7e692ba7d050cfd4e673"','fixed.source_core === "'+N.sourceCore+'"',"actual runtime source");
 replace("base.verified_accepted_modules.length === 6 && base.native_stage_count === 18","base.verified_accepted_modules.length === 8 && base.native_stage_count === 24","full native success");
 replace("all_selected_modules_admitted:valid && accepted.length === 6","all_selected_modules_admitted:valid && accepted.length === 8","all selected admission");
 if(code.slice(0,25151)!==generic)throw Error("generic changed");
 let inv=code;for(const f of [...frames].reverse()){if(f.positions_after){for(const p of [...f.positions_after].reverse()){if(inv.slice(p,p+f.after.length)!==f.after)throw Error("inverse group "+f.label);inv=inv.slice(0,p)+f.before+inv.slice(p+f.after.length);}}else{const p=f.position_utf16;if(inv.slice(p,p+f.after.length)!==f.after)throw Error("inverse single "+f.label);inv=inv.slice(0,p)+f.before+inv.slice(p+f.after.length);}}
 if(inv!==B.parserText)throw Error("complete inverse");
 return{parserText:code,staticText,frames,generic_pin:H(generic),parser_pin:H(code),static_pin:staticPin,baseline_parser_pin:H(B.parserText),baseline_static_pin:H(B.staticText)};
}
module.exports={buildParser};