
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}



function verifyResidueAuthor(input){const checks=[];function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}const f=input.files;for(const[k,v]of Object.entries(f))ck("identity:"+k,gitBlob(v.body)===v.sha);const src=f.source.body,api=JSON.parse(f.api.body),types=JSON.parse(f.types.body),audit=f.audit.body;ck("single-full9",api.endpoints.length===1&&api.endpoints[0].explicit_argument_count===9&&api.endpoints[0].argument_order.join(",")==="n,d,hd,h0,h1,h2,h3,hshape,h11");const ep=api.endpoints[0];ck("literal-full-type",src.includes(ep.full_public_type+" := by"));ck("types-exact",JSON.stringify(types.endpoints)===JSON.stringify(api.endpoints)&&types.source_git_blob===f.source.sha&&api.source_git_blob===f.source.sha);ck("full-imported-example",audit.includes(ep.full_public_type.replace("theorem "+ep.short_name,"example")+" := by")&&audit.includes("exact "+ep.name+" n d hd h0 h1 h2 h3 hshape h11"));ck("foundation-only-import",(src.match(/^import /gm)||[]).length===1&&src.startsWith("import P196.Foundations.LychrelDigitSums\n"));ck("ordinary-proofs",!/\b(sorry|admit|axiom|native_decide|norm_num)\b/.test(src));ck("canonical-value-used",src.includes("have hvalue : value d 13 = n := hd.2.2.2"));ck("centre-premise-retained",src.includes(api.support_definitions.CentreShape)&&ep.argument_order.includes("hshape"));const inv=JSON.parse(f.original_inverse.body);ck("four-full-creations",inv.files.length===4&&inv.files.every(x=>x.before===""&&gitBlob(x.after)===x.after_git_blob&&gitBlob(x.before)===x.before_git_blob));const repair=JSON.parse(f.repair.body);let forward=f.original_source.body;for(const ch of repair.changes)forward=forward.replace(ch.before,ch.after);ck("two-span-forward",repair.changes.length===2&&forward===src);let back=src;for(const ch of [...repair.changes].reverse())back=back.replace(ch.after,ch.before);ck("two-span-inverse",back===f.original_source.body);for(const key of ["api","types"]){const a=JSON.parse(f[key].body),b=JSON.parse(f["original_"+key].body);a.source_git_blob=b.source_git_blob;ck("only-source-pin:"+key,JSON.stringify(a)===JSON.stringify(b));}
const co=[];for(let i=0;i<13;i++){const w=10n**BigInt(i);ck("mod3-coefficient:"+i,w%3n===1n);ck("mod11-paired-coefficient:"+i,(w+(i%2===1?1n:-1n))%11n===0n);co.push({position:i,weight:String(w),mod3:1,mod11:w%11n===1n?1:10});}
const data=JSON.parse(f.boundary_data.body),seen=new Set(),arms=[0,0,0,0];let selected=0,zero=[];ck("complete320-size",data.rows.length===320&&data.parameter_domains.reduce((n,a)=>n*a.length,1)===320);for(const r of data.rows){const a=r.parameters;ck("valid-unique-parameters:"+a.join(","),a.length===6&&a.every((x,i)=>data.parameter_domains[i].includes(x))&&!seen.has(a.join(",")));seen.add(a.join(","));const[h1,h2,h3,h4,h5,z]=a,shape=[h4===18&&h5===9&&z<=4,h4===9&&h3===5&&h5===0&&(z===4||z===8),h4===18&&h5===0&&(z===4||z===8),h4===18&&h5===9&&z===8],m3=(10+h1+h2+h3+h4+h5+z)%3,m11=((10-h1+h2-h3+h4-h5+z)%11+11)%11;ck("saved-residues:"+a.join(","),r.mod3===m3&&r.mod11===m11);ck("shape-is-selection:"+a.join(","),shape.some(Boolean)===r.selected);if(r.selected){selected++;ck("disjoint-shape:"+a.join(","),shape.filter(Boolean).length===1);arms[shape.indexOf(true)]++;if(m11===0)zero.push({parameters:a,sum:10+h1+h2+h3+h4+h5+z,mod3:m3});}}ck("72-shapes",selected===72&&arms.join(",")==="40,8,16,8");ck("unique11zero-implies3zero",zero.length===1&&zero[0].parameters.join(",")==="13,5,14,18,9,3"&&zero[0].sum===72&&zero[0].mod3===0);return{schema:"p196-odd-thirteen-residue-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,coefficients:co,shape_arms:arms,unique_mod11zero:zero[0],actions:{lean:0,transition_generator:0,orbit_census:0,provider:0},scope:"Source/interface/inverse and exact universal residue coefficients plus existing saved320 scalar rows; not Lean kernel acceptance."};}
