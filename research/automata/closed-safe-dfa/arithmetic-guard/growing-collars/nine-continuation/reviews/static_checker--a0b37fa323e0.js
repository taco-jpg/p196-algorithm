function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}


function checkNinePacket(I,H){
 const checks=[],ck=(id,p)=>checks.push({id,pass:!!p}),same=H.equal;
 const pin=(id,raw,p)=>{const got=H.textPin(raw);for(const k of ["git_blob","bytes","sha256"])ck(id+"."+k,got[k]===p[k]);};
 const src=I.source,driver=I.driver,pub=I.types.public_types,priv=I.types.private_declarations,all=[...pub,...priv];
 pin("own.source",src,I.types.source);pin("own.driver",driver,I.types.driver.source);
 ck("own.19types",pub.length===19);ck("own.4private",priv.length===4);ck("own.13audits",I.types.ordered_audits.length===13);
 ck("own.singleImport",JSON.stringify([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer"]));
 ck("own.noncomputableDriver",driver.includes("noncomputable section"));
 ck("own.noBareWordAnnotation",!/\s:\sWord\b/.test(driver));
 ck("own.noUnprovedOrEvaluationCommand",!/^\s*(axiom|sorry|admit|#eval|#reduce|#exec)\b/m.test(src)&&!/\bnative_decide\b/.test(src));
 ck("own.sourceAuditsExact",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>"P196.OriginalArithmeticGuard.GrowingCollarNineContinuation."+x[1]),I.types.ordered_audits));
 ck("own.driverAuditsExact",same([...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),I.types.ordered_audits));
 ck("own.exampleCount",([...driver.matchAll(/^example\b/gm)]).length===19);
 for(const d of all){pin("decl."+d.name+".header",d.header,d.header_identity);pin("decl."+d.name+".whole",d.whole_declaration,d.declaration_identity);ck("decl."+d.name+".range",src.slice(d.start_utf16,d.end_utf16)===d.whole_declaration);ck("decl."+d.name+".headerPrefix",d.whole_declaration.startsWith(d.header+" :="));}
 for(const d of pub){const ex=d.header.replace(new RegExp("^"+d.kind+"\\s+"+d.name+"\\b"),"example");ck("driver."+d.name+".fullHeader",driver.includes(ex+" := by"));ck("driver."+d.name+".exactTerm",driver.includes("exact "+d.qualified_name));}
 const nodes=I.bundle.nodes,map=Object.fromEntries(nodes.map(n=>[n.module,n])),order=I.bundle.order;
 ck("closure.16",nodes.length===16);ck("closure.uniqueModules",new Set(order).size===16);ck("closure.noMissing",I.bundle.missing.length===0);
 for(const n of nodes){pin("source."+n.module,n.source_text,n.source);const actual=[...n.source_text.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));ck("imports."+n.module,same(actual,n.imports));for(const im of n.imports){if(im==="Std")continue;ck("edge."+n.module+"."+im,!!map[im]&&order.indexOf(im)<order.indexOf(n.module));}}
 ck("providers.14",I.overlay.providers.length===14);ck("providers.twoUncompiled",I.overlay.pending.length===2);
 for(const p of I.overlay.providers){const r=I.cache.restored_rows.find(x=>x.module===p.module);ck("provider."+p.module+".present",!!r);ck("provider."+p.module+".wholeRow",same(r,p.current_row));ck("provider."+p.module+".source",same(p.source,map[p.module].source));ck("provider."+p.module+".object",same(p.object,r?.object));ck("provider."+p.module+".receipt",same(p.receipt,r?.member_pins?.receipt||r?.receipt));ck("provider."+p.module+".originalRun",same(p.original_run,r?.original_run));}
 for(const p of I.overlay.pending){ck("pending."+p.module+".noReadyRow",!I.cache.restored_rows.some(r=>r.module===p.module));ck("pending."+p.module+".source",["git_blob","bytes","sha256"].every(k=>p.source[k]===map[p.module].source[k]));}
 ck("supplier.exactSource",same(I.supplier.subject.source,map["P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer"].source));
 ck("supplier.peerClosed",I.supplierPeer.status==="CLOSED_SOURCE_ONLY_UNCOMPILED");
 ck("supplier.peerSource",same(I.supplierPeer.source,I.supplier.subject.source));
 ck("supplier.peerNoFindings",I.supplierPeer.open_findings===0);
 ck("contracts.33",I.contracts.length===33);
 for(const d of I.contracts){ck("contract."+d.name+".source",same(d.source,map[d.module].source));ck("contract."+d.name+".wholeLiteral",map[d.module].source_text.includes(d.full_declaration));ck("contract."+d.name+".headerLiteral",d.full_declaration.startsWith(d.full_header));if(d.header_identity)pin("contract."+d.name+".header",d.full_header,d.header_identity);if(d.declaration_identity)pin("contract."+d.name+".whole",d.full_declaration,d.declaration_identity);}
 let forward=I.inverse.before.full_text;for(const op of [...I.inverse.operations].reverse()){ck("inverse."+op.id+".before",forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);}
 ck("inverse.forward",forward===src);let reverse=src;for(const op of [...I.inverse.operations].reverse()){ck("inverse."+op.id+".after",reverse.slice(op.after_offset_utf16,op.after_offset_utf16+op.after.length)===op.after);reverse=reverse.slice(0,op.after_offset_utf16)+op.before+reverse.slice(op.after_offset_utf16+op.after.length);}ck("inverse.reverse",reverse===I.inverse.before.full_text);
 ck("saved117",I.saved.comparisons===117);ck("saved38",I.saved.compared_words===38);ck("saved.noFindings",I.saved.open_findings.length===0);ck("saved.noNewTrajectory",Object.values(I.saved.execution).every(v=>v===0));
 ck("scope.zeroBoundary",src.includes("theorem fifth_zero_ready_step")&&src.includes("theorem fifth_zero_not_positive_formula"));
 ck("scope.differentOutgoingCap",src.includes("theorem seventh_ne_third")&&src.includes("change 7 = 9 at hh"));
 ck("scope.sameClosedInput",src.includes("(ha : M.accepts (thirdWord (n + 2)))")&&src.includes("ready_step_accepted M hc h4.1 ha"));
 return{schema:"P196_NINE_CONTINUATION_STATIC_CHECKS_V1",comparisons:checks.length,checks,open_findings:checks.filter(x=>!x.pass),execution:{lean:0,source:0,provider:0,controller:0,new_numeric_paths:0,original_endpoint_requests:0}};
}
