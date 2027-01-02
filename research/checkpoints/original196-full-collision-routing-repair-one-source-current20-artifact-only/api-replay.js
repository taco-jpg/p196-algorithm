function replayRoutingOneAPI(apiText,identityOf) {
 const api=JSON.parse(apiText),cache=new Map(),H=s=>{if(!cache.has(s))cache.set(s,identityOf(s));return cache.get(s);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p={},identities=[];
 for(const x of api.complete_texts){const got=H(x.full_text_utf8);if(!equal(got,x.identity))throw Error("Whole-text identity differs: "+x.role);if(Object.prototype.hasOwnProperty.call(p,x.role))throw Error("Duplicate role "+x.role);p[x.role]=x.full_text_utf8;identities.push({role:x.role,identity:got,pass:true});}
 if(api.complete_text_count!==36||identities.length!==36)throw Error("Expected36 complete texts");
 const control=Function(p.control_checker+";return verifyRoutingOne;")()(p,H);
 const typed=Function(p.typed_checker+";return typedRoutingOne;")()(p,H);
 const negative=Function(p.control_checker+p.source_negative_checker+";return routingSourceNegativeChecks;")()(p,H);
 const checks=[
 {label:"control338 exact reproduction",pass:control.total===338&&control.failures.length===0&&JSON.stringify(control,null,2)+"\n"===p.control_checks},
 {label:"typed40+10 exact reproduction",pass:typed.negative_cases.length===40&&typed.assertions.length===10&&typed.failures.length===0&&JSON.stringify(typed,null,2)+"\n"===p.typed_fixture},
 {label:"source23 negatives exact reproduction",pass:negative.total===23&&negative.rejected===23&&JSON.stringify(negative,null,2)+"\n"===p.source_negative_checks}
 ];
 if(checks.some(x=>!x.pass))throw Error("A complete replay result differs");
 return{schema:"ORIGINAL196_ROUTING_ONE_COMPLETE_API_REPLAY_V1",complete_API:H(apiText),full_text_count:36,identities,checks,all_pass:true,actions:{native:0,claims:0,refs:0,original_endpoint_reads:0,provider_replays:0}};
}
