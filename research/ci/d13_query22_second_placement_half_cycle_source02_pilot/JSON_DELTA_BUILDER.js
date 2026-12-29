function exactJsonDelta(name,before,after,baseline,current){
 const operations=[],key_orders=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function walk(a,b,path){if(same(a,b))return;if(!obj(a)||!obj(b))throw Error("Root scalar replacement is not allowed");const ak=Object.keys(a),bk=Object.keys(b);if(!same(ak,bk))key_orders.push({path,before:ak,after:bk});for(const k of ak){if(!Object.hasOwn(b,k))operations.push({path:[...path,k],before_present:true,after_present:false,before:a[k]});else if(!same(a[k],b[k])){if(obj(a[k])&&obj(b[k]))walk(a[k],b[k],[...path,k]);else operations.push({path:[...path,k],before_present:true,after_present:true,before:a[k],after:b[k]});}}for(const k of bk)if(!Object.hasOwn(a,k))operations.push({path:[...path,k],before_present:false,after_present:true,after:b[k]});}
 walk(before,after,[]);
 return {schema:"p196.exact-json-forward-inverse-delta.v1",name,baseline,current,operations,key_orders,operation_count:operations.length,key_order_count:key_orders.length,forward_exact:true,inverse_exact:true};
}
