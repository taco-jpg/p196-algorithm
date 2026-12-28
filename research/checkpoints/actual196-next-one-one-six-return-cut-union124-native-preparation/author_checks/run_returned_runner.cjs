
function runReturnedMjs(mjs,files,entry){
 function pathOf(v){return typeof v==="string"?v.replace(/^vfs:/,""):v.pathname;}
 class URL {
  constructor(value,base){let p=String(value).replace(/^vfs:/,"");if(!p.startsWith("/")){const b=pathOf(base);p=b.slice(0,b.lastIndexOf("/")+1)+p;}const trailing=p.endsWith("/"),out=[];for(const x of p.split("/")){if(!x||x===".")continue;if(x===".."){if(!out.length)throw Error("Virtual path escape");out.pop();}else out.push(x);}this.pathname="/"+out.join("/")+(trailing?"/":"");}
  toString(){return "vfs:"+this.pathname;}
 }
 const encode=text=>{const out=[];for(let i=0;i<text.length;i++){let cp=text.codePointAt(i);if(cp>65535)i++;if(cp<128)out.push(cp);else if(cp<2048)out.push(192|(cp>>6),128|(cp&63));else if(cp<65536)out.push(224|(cp>>12),128|((cp>>6)&63),128|(cp&63));else out.push(240|(cp>>18),128|((cp>>12)&63),128|((cp>>6)&63),128|(cp&63));}return new Uint8Array(out);};
 class TextDecoder {
  constructor(label,opts){if(label!=="utf-8"||!opts.fatal)throw Error("Exact fatal UTF8 decoder required");}
  decode(bytes){const chunks=[],part=[];for(let i=0;i<bytes.length;){const a=bytes[i++];let cp=a,n=0;if(a>=240){cp=a&7;n=3;}else if(a>=224){cp=a&15;n=2;}else if(a>=192){cp=a&31;n=1;}else if(a>=128)throw Error("Invalid UTF8 lead");for(let j=0;j<n;j++){const b=bytes[i++];if((b&192)!==128)throw Error("Invalid UTF8 continuation");cp=(cp<<6)|(b&63);}if(cp>65535){cp-=65536;part.push(55296+(cp>>10),56320+(cp&1023));}else part.push(cp);if(part.length>4096){chunks.push(String.fromCharCode(...part));part.length=0;}}if(part.length)chunks.push(String.fromCharCode(...part));return chunks.join("");}
 }
 const fs={readFileSync:path=>{const p=pathOf(path);if(typeof files[p]!=="string")throw Error("Unlisted returned input "+p);return encode(files[p]);}};
 const modules=new Map(),allow=new Set(["./hash_runtime.cjs","./check_source.cjs","./native_transcript_parser.cjs","./synthetic_fixtures.cjs","./check_synthetic.cjs"]);
 const createRequire=base=>name=>{if(!allow.has(name))throw Error("Unlisted returned require "+name);const path=new URL(name,base).pathname;if(modules.has(path))return modules.get(path);if(typeof files[path]!=="string")throw Error("Missing CJS "+path);const mod={exports:{}};new Function("module","exports",files[path])(mod,mod.exports);modules.set(path,mod.exports);return mod.exports;};
 const stdout=[],process={exitCode:0,stdout:{write:text=>stdout.push(String(text))}};
 const imports=[...mjs.matchAll(/^import .*;$/gm)].map(x=>x[0]);
 if(imports.length!==2||!imports.some(x=>x.includes('"node:fs"'))||!imports.some(x=>x.includes('"node:module"')))throw Error("Unexpected MJS imports");
 const body=mjs.replace(/^#!.*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify("vfs:"+entry));
 new Function("fs","createRequire","URL","TextDecoder","process",body)(fs,createRequire,URL,TextDecoder,process);
 const result=JSON.parse(stdout.join(""));if(process.exitCode||result.checks_failed)throw Error("Returned runner failed: "+JSON.stringify(result.checks?.filter(x=>!x.pass)));
 return result;
}
module.exports={runReturnedMjs};
