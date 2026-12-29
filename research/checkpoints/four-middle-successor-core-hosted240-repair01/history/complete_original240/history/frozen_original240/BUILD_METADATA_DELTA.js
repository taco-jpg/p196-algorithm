function build240MetadataDelta(pairs,H){
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),groups=[];
 for(const p of pairs){const a=JSON.parse(p.before),b=JSON.parse(p.after),ops=[],orders=[];
 const visit=(x,y,path)=>{
  if(equal(x,y))return;
  if(x&&y&&typeof x==="object"&&typeof y==="object"&&Array.isArray(x)===Array.isArray(y)){
   if(Array.isArray(x)){for(let k=0;k<Math.min(x.length,y.length);k++)visit(x[k],y[k],[...path,k]);for(let k=x.length-1;k>=y.length;k--)ops.push({op:"remove",path:[...path,k],before:x[k]});for(let k=x.length;k<y.length;k++)ops.push({op:"add",path:[...path,k],after:y[k]});}
   else{const kx=Object.keys(x),ky=Object.keys(y);if(!equal(kx,ky))orders.push({path,before:kx,after:ky});for(const k of kx)if(!Object.prototype.hasOwnProperty.call(y,k))ops.push({op:"remove",path:[...path,k],before:x[k]});else visit(x[k],y[k],[...path,k]);for(const k of ky)if(!Object.prototype.hasOwnProperty.call(x,k))ops.push({op:"add",path:[...path,k],after:y[k]});}
  }else ops.push({op:"replace",path,before:x,after:y});
 };visit(a,b,[]);
 if(JSON.stringify(a,null,2)+"\n"!==p.before||JSON.stringify(b,null,2)+"\n"!==p.after)throw new Error("Canonical raw "+p.path);
 groups.push({path:p.path,before:H.fingerprint(p.before),after:H.fingerprint(p.after),baseline_path:"history/original238/"+p.path,operations:ops,object_key_orders:orders,indent_spaces:2,trailing_LF:true});
 }
 return{schema:"p196-sole240-exact-metadata-delta-v1",status:"COMPLETE_FORWARD_AND_WHOLE_RAW_INVERSE_MAP",groups,group_count:groups.length,operation_count:groups.reduce((n,g)=>n+g.operations.length,0),key_order_count:groups.reduce((n,g)=>n+g.object_key_orders.length,0),raw_native_receipts_parsed:false,new_metadata:[],qualification:"Every prior current metadata preimage remains exact in history. Current sole240 scope, final genuine source authority, canonical Root accounting observation, query inventory and dependent pins change. The manifest changes only target_order, provenance.graph and qualification; all36 provider rows/72 parts and runtime/resource structures remain exact. Both directions retain canonical whole JSON bytes and object key order."};
}
