"use strict";
module.exports=function negative(texts,H,check){
const cases=[
["target order","four fixed modules",I=>{const s=JSON.parse(I["current:scope.json"]);[s.targets[0],s.targets[1]]=[s.targets[1],s.targets[0]];I["current:scope.json"]=JSON.stringify(s);}],
["stage count","scope4/9/12/126",I=>{const s=JSON.parse(I["current:scope.json"]);s.new_native_stages=3;I["current:scope.json"]=JSON.stringify(s);}],
["provider projection","seven-field projection",I=>{const p=JSON.parse(I["current:PROJECT_CLOSURE.json"]);p.old_modules[125].acceptance_kind="RETENTION_PENDING";pin(I,"PROJECT_CLOSURE.json",p);}],
["Std graph edge","P196-only exact edge",I=>{const p=JSON.parse(I["current:PROJECT_CLOSURE.json"]),k=Object.keys(p.project_edges).find(k=>p.project_edges[k].length);p.project_edges[k][0]="Std";pin(I,"PROJECT_CLOSURE.json",p);}],
["allowlist schema","exact adapter/controller/allowlist schema",I=>{const p=JSON.parse(I["current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);p.schema="p196-next-one-source-review-schema-allowlist-v1";pin(I,"SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",p);}],
["origin-cache status","actual origin-cache status/schema",I=>{const p=JSON.parse(I["current:ORIGIN_CACHE_BINDING.json"]);p.status="VERIFIED";pin(I,"ORIGIN_CACHE_BINDING.json",p);}]
];
function pin(I,n,p){const s=JSON.stringify(p,null,2)+"\n";I["current:"+n]=s;const key="current:prepare_next_history_gate.py",b=I[key],m=b.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m),pins=JSON.parse(m[1]);pins[n]=H(s);I[key]=b.replace(m[0],"INPUT_PINS="+JSON.stringify(pins,null,1));}
const rows=[];for(const [name,wanted,change]of cases){const I={...texts};change(I);let error=null;try{check(I,H);}catch(e){error=String(e.message||e);}const pass=typeof error==="string"&&error.startsWith(wanted);rows.push({name,expected_failure:wanted,actual_failure:error,pass});if(!pass)throw Error("Wrong rejection: "+name);}
return {schema:"p196-next-four-new-negative-checks-v1",checks_passed:rows.length,checks_failed:0,cases:rows,prior_synthetic_suites_replayed:0,original_parser_invocations:0};
};
