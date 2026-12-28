function(C,A,G){
 const out=[],ck=(n,p)=>{out.push({name:n,pass:!!p});if(!p)throw Error(n)},S=C.source;
 ck("same-return-width4-unrestricted-second",A.scope.same_k_R_h&&A.scope.width_minimum===4&&!A.scope.second_coefficient_supplied&&A.scope.second_bound_from_actual_row);
 ck("terminal-scan12-retained",A.scope.current_cells_maximum===11&&A.scope.successor_scan_maximum===12&&A.scope.scan12_may_equal_length);
 ck("one-public-endpoint",A.public_types.length===1&&S.includes(A.public_types[0].header+" := by"));
 ck("no-placeholder",!/(\bsorry\b|\badmit\b|\bsorryAx\b|\baxiom\s|\bnative_decide\b)/.test(S));
 for(const x of A.declarations)ck("own:"+x.name,x.start_utf16<=x.type_end_utf16&&x.type_end_utf16<=x.end_utf16&&S.slice(x.start_utf16,x.end_utf16).trimEnd()===x.definition&&S.slice(x.start_utf16,x.type_end_utf16).trimEnd()===x.header&&G.textPin(x.definition).git_blob===x.definition_pin.git_blob);
 for(const x of A.consumed_supplier_spans){const s=C["supplier:"+x.module];ck("supplier:"+x.module+"."+x.name,x.start_utf16<=x.type_end_utf16&&x.type_end_utf16<=x.end_utf16&&s.slice(x.start_utf16,x.end_utf16).trimEnd()===x.definition&&s.slice(x.start_utf16,x.type_end_utf16).trimEnd()===x.header&&G.textPin(x.definition).git_blob===x.definition_pin.git_blob);}
 for(const x of A.exact_private_aliases)ck("alias:"+x.alias,S.includes(x.macro_text)&&G.textPin(C["supplier:"+x.module]).git_blob===x.supplier_source.git_blob);
 function sc(q,t,u){const L=[u%2],H=Array(5);H[4]=t;for(let j=0;j<4;j++)L[j+1]=Math.floor((q[j]+L[j])/10);for(let j=3;j>=0;j--)H[j]=Math.floor((q[j]+H[j+1])/10);return{H,q:q.map((z,j)=>(z+L[j])%10+(u%2?(z+H[j+1])%10:((j?q[j-1]:0)+H[j])%10))};}
 function pt(q,t,u){const h=sc(q,t,u).H[1];return u===9?q[0]<=3&&h===0||4<=q[0]&&q[0]<=7&&h===1:u===11?[1,3].includes(q[0])&&h===0||[5,7].includes(q[0])&&h===1:q[0]===3&&h===0||q[0]===7&&h===1;}
 const rows=[];
 for(const a of [3,12])for(let b=0;b<19;b++)for(let s=0;s<2;s++)for(let t=0;t<2;t++){const q=sc([a,b,18,18],s,8).q,p=pt(q,t,9);ck("shape:"+[a,b,s,t],!p||(q[0]===3&&3<=q[1]&&q[1]<=8&&q[2]===q[1]+6&&q[3]===18));rows.push({a,b,s,t,q,p});}
 for(let x=3;x<=8;x++)for(let mask=0;mask<32;mask++){const t=Array.from({length:5},(_,j)=>(mask>>j)&1),q9=[3,x,x+6,18],q10=sc(q9,t[0],9).q,q11=sc(q10,t[1],10).q,q12=sc(q11,t[2],11).q,q13=sc(q12,t[3],12).q,p=pt(q11,t[2],11)&&pt(q13,t[4],13);ck("filter:"+x+","+mask,!p||[4,6,7].includes(x));rows.push({x,t,q9,q10,q11,q12,q13,p});}
 ck("344-complete-scalar-cases",rows.length===344);
 return{schema:"p196.e8.three-twelve.root-independent.v1",status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",check_count:out.length,checks:out,independent_scalar_cases:344,rows,compiler_calls:0,accepted_proof_rebuilds:0,accepted_proof_replays:0};
}
