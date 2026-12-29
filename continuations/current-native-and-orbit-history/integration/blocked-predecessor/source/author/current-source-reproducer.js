"use strict";
return function reproduceCurrentIntegration(H,input){
 const check=(ok,msg)=>{if(!ok)throw Error(msg);},same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const expected={bytes:9516734,git_blob:"f0e6bd581c204813a5e22bc1437cae7ece331c31",sha256:"5d7b7f6d0e24f8cea506cc46b38ed1b767d2d1be6dd5ea8b00bb0743bfbfc39d"};
 const helper={bytes:58459,git_blob:"47006664808c628cd670a43e37c554c2a2ea7174",sha256:"514c404983c0b5496fa1ba32fede494c471247d443d60813452cdf089d7f7a71"};
 check(same(H.pin(input.helper_utf8),helper),"Exact reviewed integration helper");
 const result=new Function(input.helper_utf8)()(H).bind(input.binding_inputs);
 const raw=JSON.stringify(result,null,2)+"\n";
 check(same(H.pin(raw),expected),"Exact complete deterministic integration result");
 return {complete_utf8:raw,identity:expected,result};
};