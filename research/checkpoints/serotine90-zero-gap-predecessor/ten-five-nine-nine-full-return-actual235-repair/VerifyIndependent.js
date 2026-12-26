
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



function verifyNormalizationIndependent(i){const checks=[];function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}const f=i.author_input.files;for(const[k,v]of Object.entries(f))ck("exact-file:"+k,gitBlob(v.text)===v.git_blob&&utf8(v.text).length===v.utf8_bytes);const old=f.original.text,src=f.selected.text,ol=old.split("\n"),nl=src.split("\n");let p=0;const blocks=[];for(let j=0;j<nl.length;){if(nl[j]===ol[p]){p++;j++;continue;}const start=j,rows=[];while(j<nl.length&&nl[j]!==ol[p])rows.push(nl[j++]);blocks.push({source_line:start+1,old_line:p+1,prefix:ol.slice(0,p).join("\n")+"\n",text:rows.join("\n")+"\n"});}ck("only-insertions",p===ol.length);ck("exact12-blocks",blocks.length===12);let ng=0,generic=0,ordinary=0;for(const[k,b]of blocks.entries()){const calls=[...b.prefix.matchAll(/obtain ⟨([^⟩]+)⟩ :=\n    (late_column_facts|late_nongrowing_cell) (\w+) (\w+) ([23]) \w+ \(by omega\)(?: \w+)?\n/g)],m=calls.at(-1);ck("adjacent-helper:"+k,!!m&&m.index+m[0].length===b.prefix.length);const names=m[1].split(",").map(x=>x.trim()),q=m[3],L=m[4],n=Number(m[5]),next=n+1;ck("helper-tuple-arity:"+k,names.length===(m[2]==="late_column_facts"?6:7));let expect="  change carry "+q+" "+next+" ≤ 1 at "+names[2]+"\n"+"  change carry "+q+" ("+L+"-"+next+") ≤ 1 at "+names[3]+"\n"+"  change carry "+q+" "+next+" = ("+q+" "+n+" + carry "+q+" "+n+") / 10 at "+names[4]+"\n"+"  change ("+q+" "+n+" + carry "+q+" ("+L+"-"+next+")) / 10 = carry "+q+" ("+L+"-"+n+") at "+names[5]+"\n";if(names.length===7){ng++;expect+="  change ("+q+" "+n+" + carry "+q+" "+n+") % 10 + ("+q+" "+n+" + carry "+q+" ("+L+"-"+next+")) % 10 =\n    nextColumns "+q+" "+L+" "+n+" at "+names[6]+"\n";}else generic++;ck("independently-derived-normal-form:"+k,expect===b.text);ordinary+=(b.text.match(/^\s*change /gm)||[]).length;}ck("54-changes-six-plus-six",ordinary===54&&ng===6&&generic===6);
function declarations(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_']+)/gm)];return ms.map((m,k)=>({name:m[1],kind:m[0].includes("theorem")?"theorem":"def",block:s.slice(m.index,k+1<ms.length?ms[k+1].index:s.length)}));}const a=declarations(old),b=declarations(src);ck("declaration-order",a.map(x=>x.name).join(",")===b.map(x=>x.name).join(","));let defs=0,heads=0;for(let k=0;k<a.length;k++)if(a[k].kind==="def"){defs++;ck("literal-support-definition:"+a[k].name,a[k].block===b[k].block);}else{heads++;ck("same-theorem-type:"+a[k].name,a[k].block.split(":= by")[0]===b[k].block.split(":= by")[0]);}ck("seven-defs-fourteen-theorems",defs===7&&heads===14);const pub="theorem four_incoming_ten_five_nine_nine_return";ck("entire-public-proof-suffix-literal",old.slice(old.indexOf(pub))===src.slice(src.indexOf(pub)));ck("no-holes-or-new-axioms",!/\b(sorry|admit|axiom|native_decide)\b/.test(src));const author=new Function(i.author_verifier+";return verifyFullReturn235Repair;")()(i.author_input);ck("author48-exact",JSON.stringify(author)===JSON.stringify(i.author_checks)&&author.check_count===48);const report=JSON.parse(f.raw_report.text);ck("actual235-failure-context",report.source_commit==="f8ceef77b16bcad28a312f9a39c077e96d349caa"&&report.phases.build.status==="failed");return{schema:"p196-full-return235-independent-normalization-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,normalization_blocks:blocks.map(({prefix,...x})=>x),literal_definitions:defs,preserved_theorem_headers:heads,source_changes:12,ordinary_changes:54,author48_exact:true,scope:"Independent call-site derivation of definitionally equal helper facts; exact source/header preservation and genuine saved diagnostic. Not a native compilation result."};}
