
function replaceAllRequired(source,patches){
 for(const [before,after] of patches){if(!source.includes(before))throw Error("Missing exact source patch: "+before);source=source.split(before).join(after);}
 return source;
}
function buildInverseSource(base,patches,variant){
 if(variant==="ascending")return base;
 if(variant==="descending")return replaceAllRequired(base,patches.descending);
 if(variant==="high_carry")return replaceAllRequired(replaceAllRequired(base,patches.descending),patches.bits);
 if(variant==="guided")return replaceAllRequired(base,patches.guided);
 if(variant==="partial_guidance")return replaceAllRequired(replaceAllRequired(base,patches.guided),patches.optionalCuts);
 throw Error("Unknown inverse variant");
}
