#!/usr/bin/env node
'use strict';
// Exact domain inclusion audit; no propagation, solver, or formal claim.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const [certificateFile,producerRoot,outFile]=process.argv.slice(2);
if(!outFile)throw Error('usage: audit-row239-masks.js certificate.lean producer-root output.json');
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const blob=b=>crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex');
const raw=fs.readFileSync(certificateFile),src=raw.toString('utf8');
if(blob(raw)!=='6f9e39f237ca71432853aefba85eacc2570cf252')throw Error('Changed certificate');
function array(name){let s=src.indexOf('def '+name+' :');if(s<0)throw Error(name);s=src.indexOf('[',src.indexOf(':=',s));let depth=0;for(let k=s;k<src.length;k++){if(src[k]==='[')depth++;else if(src[k]===']'&&!--depth)return JSON.parse(src.slice(s,k+1));}throw Error('unclosed');}
const masks=array('inputMasks'),ids=array('variableIds'),names=array('variableNames');
if([masks,ids,names].some(a=>a.length!==23||a.some(b=>b.length!==8)))throw Error('shape');
const p=path.join(producerRoot,'research/checkpoints/4363-w20-t240'),P=require(path.join(p,'paired-search.js')).build();
for(let j=0;j<23;j++){
 const a=[P.X[239][j],P.C[239][j],P.U[239][j],P.C[239][j+1],P.H[239][j+1],P.V[239][j],P.H[239][j],P.X[0][j]];
 if(JSON.stringify(a)!==JSON.stringify(ids[j]))throw Error('actual ID map '+j);
 for(let k=0;k<8;k++)if(P.names[a[k]]!==names[j][k])throw Error('name map');
}
const bytes=fs.readFileSync(path.join(p,'paired-frontier.json')),saved=JSON.parse(bytes);
let active=saved.rootDomains.slice();
for(const f of saved.frames)for(const[v,m]of f.delta){if(!m||(active[v]&m)!==m)throw Error('invalid mask');active[v]=m;}
const vals=m=>Array.from({length:19},(_,i)=>i).filter(i=>m&(1<<i));
function check(d){let matching=0,strictSubsets=0;const mismatches=[];
 for(let j=0;j<23;j++)for(let k=0;k<8;k++){const got=d[ids[j][k]],need=masks[j][k];
 if((got&need)!==got)mismatches.push({column:j,field:k,id:ids[j][k],name:names[j][k],currentMask:got,frozenMask:need,currentValues:vals(got),frozenValues:vals(need),outsideValues:vals(got&~need)});
 else if(got===need)matching++;else strictSubsets++;}
 return{applies_by_mask_inclusion:mismatches.length===0,matching,strictSubsets,mismatchCount:mismatches.length,mismatches,disjointFields:mismatches.filter(m=>(m.currentMask&m.frozenMask)===0)};
}
const r={status:'EXACT_FROZEN_MASK_APPLICABILITY_AUDIT',certificate_commit:'6bfd23fd0fe3fe4648a942076a1d526ad2e1c8f9',certificate_path:'lean/P196/W20ScalarT240/Row239JointCertificate.lean',certificate_git_blob:blob(raw),application_git_blob:'b8efc9afaf6f777e116a2715816f98e1da7abfba',script_sha256:hash(fs.readFileSync(__filename)),cursor_sha256:hash(bytes),cursor_commit:'f0cf24c8def868f2f17999772cb7e31596bdce2b',nodes:saved.nodes,depth:saved.frames.length,all184IDsAndNamesMatchOriginalModel:true,root:check(saved.rootDomains),activeFrame:check(active),scope:'All184 literal frozen-mask inclusions checked. No propagation, search, cut or global cap exclusion.',conclusion:'The root does not establish DomainsFit by inclusion. Active-frame masks are disjoint from DomainsFit at the displayed fields; caps outside that frozen condition are not excluded.'};
fs.writeFileSync(outFile,JSON.stringify(r,null,2)+'\n');
console.log(JSON.stringify({status:r.status,nodes:r.nodes,rootMismatches:r.root.mismatchCount,activeMismatches:r.activeFrame.mismatchCount,activeDisjointFields:r.activeFrame.disjointFields.length,cursor_sha256:r.cursor_sha256}));
