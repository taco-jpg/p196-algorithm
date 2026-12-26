function(text, env) {
 let i=0;
 const ws=()=>{while(/\s/.test(text[i]||'')&&i<text.length)i++;};
 const fail=msg=>{throw Error(msg+' at '+i);};
 function str(){const q=text[i++];let s='';while(i<text.length){let c=text[i++];if(c===q)return s;if(c==='\\'){let d=text[i++];const e={n:'\n',r:'\r',t:'\t',"\\":"\\","'":"'","\"":"\""};if(!(d in e))fail('Unsupported literal escape');c=e[d];}s+=c;}fail('Unterminated literal');}
 function atom(){ws();const c=text[i];if(c==="'"||c==='"')return str();if(c==='{'){i++;const o={};ws();if(text[i]==='}'){i++;return o;}while(true){ws();const k=str();ws();if(text[i++]!==':')fail('Dictionary colon');if(Object.prototype.hasOwnProperty.call(o,k))fail('Duplicate key');o[k]=expr();ws();if(text[i]==='}'){i++;return o;}if(text[i++]!==',')fail('Dictionary comma');ws();if(text[i]==='}'){i++;return o;}}}
 if(c==='['){i++;const a=[];ws();if(text[i]===']'){i++;return a;}while(true){a.push(expr());ws();if(text[i]===']'){i++;return a;}if(text[i++]!==',')fail('List comma');ws();if(text[i]===']'){i++;return a;}}}
 const n=/^[0-9]+/.exec(text.slice(i));if(n){i+=n[0].length;return Number(n[0]);}
 const name=/^[A-Za-z_][A-Za-z0-9_]*/.exec(text.slice(i));if(!name)fail('Literal or pinned variable');i+=name[0].length;const k=name[0];if(k==='True')return true;if(k==='False')return false;if(k==='None')return null;if(!Object.prototype.hasOwnProperty.call(env,k))fail('Unbound literal variable '+k);return env[k];}
 function power(){let v=atom();ws();if(text.slice(i,i+2)==='**'){i+=2;const r=power();if(typeof v!=='number'||typeof r!=='number')fail('Integer power operands');v=v**r;}return v;}
 function expr(){let v=power();ws();while(text[i]==='*'&&text[i+1]!=='*'){i++;const r=power();if(typeof v!=='number'||typeof r!=='number')fail('Integer product operands');v*=r;ws();}return v;}
 const value=expr();ws();if(i!==text.length)fail('Unexpected literal suffix');return value;
}