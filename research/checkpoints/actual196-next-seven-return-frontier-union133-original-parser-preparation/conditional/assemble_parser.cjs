"use strict";
function assemble(baselineParser,template,staticText,H){
 const exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const baselinePin={bytes:39432,sha256:"982f3fe1df8f3cfb238d1fdb22226521171ad55897155ba00d96e7fd0a2cd267",git_blob:"fdb4bc505a11e8fea5b5111caeacb903f67c94ad"};
 if(!exact(H(baselineParser),baselinePin))throw Error("Exact reviewed d84b parser required");
 const s=JSON.parse(staticText);
 if(s.schema!=="p196-next-seven-return-frontier-union133-parser-static-v1")throw Error("Current static schema required");
 if(!/^[a-f0-9]{40}$/.test(s.source_core))throw Error("Actual current runtime core required");
 if(!exact(s.fixed_counts,{modules:7,endpoints:16,native_stages:21,retained_providers:133,prospective_modules:140}))throw Error("Exact7/16/21/133/140 required");
 if(Object.keys(s.expectedOldObjects).length!==133)throw Error("Actual133 object map required");
 if(s.scope_template.targets.length!==7||s.fullTypes.modules.length!==7)throw Error("Seven exact complete targets required");
 const substitutions=[
  {before:"__ACTUAL_RUNTIME_CORE_PENDING__",after:s.source_core},
  {before:"__ACTUAL_STATIC_PACKET_PIN_PENDING__",after:JSON.stringify(H(staticText))}
 ];
 let source=template;for(const f of substitutions){if(source.split(f.before).length!==2)throw Error("Unique template slot required");source=source.replace(f.before,f.after);}
 if(source.slice(0,25151)!==baselineParser.slice(0,25151)||source.includes("__ACTUAL_"))throw Error("Literal generic and complete actual bindings required");
 let inverse=source;for(const f of substitutions.slice().reverse()){if(inverse.split(f.after).length!==2)throw Error("Unique inverse slot required");inverse=inverse.replace(f.after,f.before);}
 if(inverse!==template)throw Error("Exact template inverse required");
 return{source,source_pin:H(source),static_pin:H(staticText),substitutions,generic_pin:H(source.slice(0,25151)),parser_function_evaluations:0};
}
module.exports={assemble};
