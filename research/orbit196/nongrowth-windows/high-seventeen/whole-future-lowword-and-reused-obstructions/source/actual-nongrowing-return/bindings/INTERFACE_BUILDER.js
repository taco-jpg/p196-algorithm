function makeInterface(A,previous){
 const I=A.build_input,O=A.outputs,P=new Function(I.parser+";return{prop,project,spine,afterArrows,compact};")(),nf=P.compact;
 const pal=P.prop(I.sourceNewPal).right,strip=s=>s.replace(/^\s*let [^\n]*\n/gm,"");
 const paths={nongrowingReturn:{path:[2]}};
 for(const[k,v]of Object.entries(previous.paths))paths[k]={path:[1,...v.path]};
 for(const v of Object.values(paths))v.exact_type=P.project(pal,v.path).raw;
 const branch=[...I.guards,"ss 16=4","ff 18=4","dd 19=3","dd 20=17"];
 const guarded=P.afterArrows(P.prop(strip(paths.nongrowingReturn.exact_type)),branch);
 if(nf(guarded.raw)!==nf(I.result))throw Error("nongrowing result projection");
 const ret=P.afterArrows(P.prop(strip(paths.growingReturn.exact_type)),branch);
 if(nf(P.spine(ret)[0].raw)!=="qq19=14"||nf(P.spine(ret)[1].raw)!=="ss19=6")throw Error("base19 projection");
 const inlet=P.spine(P.afterArrows(P.prop(strip(paths.inlet.exact_type)),branch.slice(0,-2))),frame=P.spine(inlet[0]);
 if(frame.length!==19)throw Error("future frame19");
 const result=P.spine(guarded);if(result.length!==9)throw Error("common8 plus rows");
 const rows=[result[8].left,result[8].right.left,result[8].right.right].map(P.spine);
 if(JSON.stringify(rows.map(r=>r.length))!=="[6,5,6]")throw Error("row shapes");
 return{
 schema:"direct196-d3-nongrowing-return-future-interface-v1",status:"EXACT_TYPED_PROJECTIONS_SOURCE_ONLY",
 source:O.source.pin,audit:O.audit.pin,paths,
 application:"Apply nongrowingReturn at the unchanged eight F equalities, then S16four/F18four/D19three/D20seventeen. Its common8 and three alternatives are the entire Root19 specialization.",
 common8:result.slice(0,8).map(n=>n.raw),
 rows:rows.map((r,j)=>({index:j,fields:r.map(n=>n.raw)})),
 base19:{projection:"growingReturn",Q:"hReturn.1",S:"hReturn.2.1",values:"Q19fourteen/S19six"},
 futureRows:{S:"ss := nextColumns qq (U+3)",V:"vv := nextColumns ss (U+4)",W:"futureW := nextColumns vv ((U+3)+1)",width:"(U+3)+1 = U+4",separate_from_earlier_witnesses:true},
 frameFields:frame.map((n,j)=>({zero_based:j,type:n.raw})),
 definitionalMaps:[
  {indices:[19,20,21],type:"nextColumns ss ((U+3)+1) j=vv j",proof:"rfl"},
  {indices:[20,21],type:"nextColumns vv ((U+3)+1) j=futureW j",proof:"rfl"}],
 sameAllColumnGuard:inlet[5].raw,
 guardProjection:"hInlet.2.2.2.2.2",
 inheritedGuardIndices:[20,21],newGuardApplications:[],
 globalDefinitionalMaps:["∀ j, nextColumns ss ((U+3)+1) j=vv j","∀ j, nextColumns vv ((U+3)+1) j=futureW j"],
 strictRoom:"All19/20/21 indices lie below(U+3)+1 from the retained27<=N and U=N+1; The new supplier needs only21<(U+3)+1.",
 futureWAdmissibility:{source:I.foundation.pin,endpoint:"admissible_next",arity:3,arguments:["vv","((U+3)+1)","hVA"],normalization:"Unfold nextWidth and use retained hVNG:carry vv ((U+3)+1)=0. This exact endpoint is available to a later consumer; the ledger adds no public theorem."},
 scope:"Same original24 and whole8f3811f are retained. No earlier M/w is identified with futureV/W. Global W<=9/all-carry-zero reuse is a distinct Support388 supplier, not assumed by this source.",
 native:0
 };
}