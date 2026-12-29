"use strict";
function assemble(baselineParser,template,staticText,H){
 const exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const baselinePin={"bytes":39455,"sha256":"bb95c2a2bb42b14feda1e85172eeefc3ed074ca7342556018e369c38eb6e574a","git_blob":"8ccbfff44a019cbcf4c0f3eb6ae76c8238195aba"};
 if(!exact(H(baselineParser),baselinePin))throw Error("Exact reviewed d30dc parser required");
 const s=JSON.parse(staticText);
 if(s.schema!=="p196-next-two-return-frontier-union138-parser-static-v1")throw Error("Current static schema required");
 if(!/^[a-f0-9]{40}$/.test(s.source_core))throw Error("Actual current runtime core required");
 if(!exact(s.fixed_counts,{modules:2,endpoints:3,native_stages:6,retained_providers:138,prospective_modules:140}))throw Error("Exact2/3/6/138/140 required");
 if(Object.keys(s.expectedOldObjects).length!==138)throw Error("Actual138 object map required");
 if(!s.controller_pin||!s.provider_union_pin||!s.scope_template||!s.expected_workflow_name||!s.expected_step_names)throw Error("Actual complete runtime bindings required");
 if(s.scope_template.targets.length!==2||s.fullTypes.modules.length!==2||s.fullTypes.new_endpoint_count!==3)throw Error("Two exact complete targets and three endpoints required");
 if(s.scope_template.old_module_count!==138||s.scope_template.new_native_stages!==6)throw Error("Current prepared scope required");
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
