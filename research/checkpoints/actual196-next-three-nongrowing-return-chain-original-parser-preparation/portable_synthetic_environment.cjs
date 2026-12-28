"use strict";
/* Restricted in-memory host for the unchanged returned synthetic runner.
 * This V8 host lacks URL/TextEncoder/TextDecoder. Only the runner's fixed
 * file:///synthetic/ paths and strict UTF8 operations are supplied here.
 * No filesystem, network, process launch or actual original is accessible.
 */
function runPortableReturnedSynthetic(mjs,files){
  const h={exports:{}};new Function("module","exports",files["hash_runtime.cjs"])(h,h.exports);
  const U=h.exports.U;
  class SyntheticFileURL {
    constructor(value,base){
      const raw=String(value);
      let href;
      if(/^file:\/\/\/synthetic\/[A-Za-z0-9_.-]+$/.test(raw))href=raw;
      else if(/^[.][/][A-Za-z0-9_.-]+$/.test(raw)&&String(base)==="file:///synthetic/reproduce.mjs")
        href="file:///synthetic/"+raw.slice(2);
      else throw Error("Unlisted synthetic URL");
      this.href=href;this.pathname=href.slice("file://".length);
    }
    toString(){return this.href;}
  }
  class SyntheticTextEncoder {encode(text){return U.utf8encode(String(text));}}
  class SyntheticTextDecoder {
    constructor(label,options){if(label!=="utf-8"||options?.fatal!==true)throw Error("Strict UTF8 only");}
    decode(bytes){return U.utf8decode(bytes);}
  }
  const a={exports:{}};
  new Function("module","exports","URL","TextEncoder","TextDecoder",files["run_returned_runner.cjs"])(
    a,a.exports,SyntheticFileURL,SyntheticTextEncoder,SyntheticTextDecoder);
  return a.exports.runReturnedSyntheticReproducer(mjs,files);
}
module.exports={runPortableReturnedSynthetic};
