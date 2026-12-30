"use strict";
/* Recover only the independent authored source-review input. No actual reader or native operation. */
function assembleA0Consumer25IndependentSourceInput(manifestWrapper,templateWrapper,authorSourceWrapper,U){
 const need=(v,m)=>{if(!v)throw Error("Independent A0 source assembly: "+m);};
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 function auth(w,expected,label){need(w&&typeof w.body==="string"&&w.record,"Complete "+label);const actual=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));U.assertIdentity(actual,pin(w.record),label);if(expected)U.assertIdentity(actual,pin(expected),label+" expected");return actual;}
 auth(manifestWrapper,null,"manifest");const m=JSON.parse(manifestWrapper.body);
 need(m.schema==="p196-a0-consumer25-independent-source-input-manifest-v1"&&m.storage==="COMPLETE_AUTHORED_INPUT_REUSED_PLUS_EXACT_REVIEW_TEMPLATE","Manifest schema/storage");
 auth(templateWrapper,m.review_template,"review template");auth(authorSourceWrapper,m.author_source_input,"complete authored source input");
 const value=JSON.parse(templateWrapper.body);need(value.schema==="p196-a0-consumer25-independent-actual-source-input-v1"&&value.authored_source_input===null,"Unbound review input assembly slot");
 value.authored_source_input={body:authorSourceWrapper.body,record:pin(authorSourceWrapper.record)};
 const body=JSON.stringify(value,null,2)+"\n",record=U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
 U.assertIdentity(record,pin(m.complete_independent_input),"Complete independent source input");
 return {body,record,value,assembly_only:true,actual_reader_invocations:0,native_invocations:0};
}
