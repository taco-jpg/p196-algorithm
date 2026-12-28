function makeEvidenceChecks(key,inputPins){
const H=eval(load("rootHashModuleCode")+";({describe})");
const canonical=v=>v===undefined?"<undefined>":v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
const compact=v=>{if(v===undefined)return{missing:true};const s=canonical(v);return s.length<1000?v:{canonical_json:H.describe(s),kind:Array.isArray(v)?"array":typeof v,entries:typeof v==="object"&&v!==null?Object.keys(v).length:null};};
const rows=[];
function eq(id,actual,expected){if(rows.some(r=>r.id===id))throw Error("Duplicate comparison "+id);const pass=actual!==undefined&&expected!==undefined&&canonical(actual)===canonical(expected);rows.push({id,pass,actual:compact(actual),expected:compact(expected)});store(key+":partial",rows);return pass;}
function yes(id,value){return eq(id,value,true);}
function finish(extra={}){const r={schema:"p196.independent.sparse_certificate0001.actual_saved_evidence_comparisons.v1",status:rows.every(r=>r.pass)?"PASS":"FINDING_OR_REVIEWER_SELECTOR_REQUIRES_RESOLUTION",input_pins:inputPins,successful_comparisons:rows.filter(r=>r.pass).length,failed_comparisons:rows.filter(r=>!r.pass).length,rows,reviewer_subject_calls:0,reviewer_original_calls:0,reviewer_observer_calls:0,reviewer_decoder_calls:0,...extra};store(key,r);store(key+":raw",JSON.stringify(r,null,2)+"\n");return r;}
return{eq,yes,finish,canonical};
}
