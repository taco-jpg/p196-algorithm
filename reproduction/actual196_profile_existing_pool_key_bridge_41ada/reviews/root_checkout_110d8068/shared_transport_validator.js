function validateCheckoutSupplement(I,H){
 const out=[]; const ok=(label,v)=>{out.push({label,pass:!!v});if(!v)throw Error(label);};
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 const slice=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<=i)throw Error('missing span');return s.slice(i,j);};
 let block=I.sharedParent;
 const changes=[['p196-original-numeric-extension-checkout-payload-index-v1','p196-existing-pool-key-bridge-checkout-payload-index-v1',1],['1953','1271',2],['8313348','5361593',4],['167102941','90878919',1]];
 for(const[a,b,n]of changes){ok('checkout literal count '+a,block.split(a).length-1===n);block=block.split(a).join(b);}
 ok('checkout complete byte identity modulo eight declared literal substitutions',block===I.sharedCurrent);
 let guard=slice(I.sharedCoordinator,'def verify_original_failure(','def execute(');
 const D=I.guardDerivation;
 ok('guard initial digest',H(guard)===D.parent.sha256&&bytes(guard)===D.parent.bytes);
 let substitutions=0;for(const[o,x]of D.operations.entries()){ok('guard operation before '+o,H(guard)===x.before.sha256&&bytes(guard)===x.before.bytes);const n=guard.split(x.old_text).length-1;ok('guard exact count '+o,n===x.count);guard=guard.split(x.old_text).join(x.new_text);substitutions+=n;ok('guard operation after '+o,H(guard)===x.after.sha256&&bytes(guard)===x.after.bytes);}
 ok('guard complete current bytes',guard===slice(I.currentCoordinator,'def verify_prior_transport_failure(','def execute('));
 ok('guard counts',D.operation_count===15&&substitutions===18&&D.exact_inverse===true);
 for(const[k,value]of Object.entries({REQUIREMENTS_SHA:I.expected.requirements_sha256,CHECKOUT_INDEX_SHA:I.expected.checkout_payload_index_sha256,CHECKOUT_TREE:I.expected.checkout_payload_tree})){ok('restorer named consumer '+k,I.restorer.includes(k+" = '"+value+"'"));}
 ok('restorer index exact bytes',I.restorer.includes('CHECKOUT_INDEX_BYTES = '+I.indexBytes));
 ok('coordinator plan named consumer',I.currentCoordinator.includes("PLAN_SHA = '"+I.expected.plan_sha256+"'"));
 ok('coordinator fresh protected count',I.currentCoordinator.includes("PROTECTED_COUNT = int('2356')"));
 ok('no old log retry in source',!I.currentCoordinator.includes('/logs')&&!I.restorer.includes('/logs'));
 return{status:'PASS_INDEPENDENT_SHARED_TRANSPORT_SOURCE_SUPPLEMENT',checks:out.length,all_pass:true,results:out,shared_checkout_substitutions:8,guard_operations:15,guard_substitutions:18,subject_calls:0,AST_calls:0,compiler_calls:0,proof_calls:0,original_intake_calls:0};
}
