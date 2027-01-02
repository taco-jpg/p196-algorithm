function makePreflight(source){
 const q=source.indexOf("function buildFinite196Native31Adoption"),stop=source.indexOf("  const members=new Map(),seenReadback=new Set();",q);
 if(q<0||stop<q)throw Error("unique authority-only stopping boundary");
 let pre=source.slice(0,stop).replace("function buildFinite196Native31Adoption(input)","function preflightNative31AdopterAuthority(input)");
 const a='  const require=(ok,label)=>{if(!ok)throw Error("Native31 adoption input: "+label);};',b='  const checks=[];\n  const require=(ok,label)=>{checks.push({label,matched:!!ok});if(!ok)throw Error("Native31 authority/custody preflight: "+label);};';
 if(pre.split(a).length!==2)throw Error("require statement");pre=pre.replace(a,b);
 return pre+'  return {schema:"P196_NATIVE31_ADOPTER_AUTHORITY_CUSTODY_PREFLIGHT_V1",status:"STATIC_AUTHORITY_AND_CUSTODY_CHECKED",comparisons:checks.length,findings:[],checks,execution:{actual_adopter_invocations:0,actual_observer_invocations:0,native:0,source:0,original_endpoints:0,refs:0},scope:"Exact source prefix only; stops before partition/admission/provider/output construction."};\n}\n';
}
