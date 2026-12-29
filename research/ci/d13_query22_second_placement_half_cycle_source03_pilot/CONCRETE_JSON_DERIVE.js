function deriveHalfCycleJson(role,baseline,baselinePin,current,path){
 const E=eval("("+load("packet:JSON_DELTA_ENGINE_SOURCE")+")")(),H=eval("("+load("packet:LOW_MEMORY_SHA256_SOURCE")+")"),G=eval("("+load("packet:LOW_MEMORY_GIT_SHA1_SOURCE")+")");
 const raw=JSON.stringify(current,null,2)+"\n",pin={blob:G(raw),...H(raw),path},d=E.make(baseline,current);
 const forward=JSON.stringify(E.apply(baseline,d)),inverse=JSON.stringify(E.apply(current,d,true));
 if(forward!==JSON.stringify(current)||inverse!==JSON.stringify(baseline))throw Error(role+" whole inverse mismatch");
 return {value:current,raw,pin,delta:{schema:"p196.exact-json-structural-delta.v1",role,baseline:baselinePin,current:pin,...d,operation_count:d.operations.length,key_order_count:d.key_orders.length,whole_forward_exact:true,whole_inverse_exact:true,consumer_execution:false}};
}
