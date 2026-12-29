function upperPropagationGraphCodec() {
  "use strict";
  const schema = "p196-lossless-upper-propagation-graph-codec/v1";
  const ensure = (ok, message) => { if (!ok) throw Error(message); };
  function pack(graph, sourceIdentity) {
    ensure(graph && graph.schema === "p196-q1-upstream-saved-word-propagation/v1", "Unexpected source graph");
    const integer_vectors = [], object_keys = [];
    const vectors = new Map(), shapes = new Map();
    function encode(value) {
      if (Array.isArray(value)) {
        if (value.length > 0 && value.every(Number.isSafeInteger)) {
          const key = JSON.stringify(value);
          let index = vectors.get(key);
          if (index === undefined) {
            index = integer_vectors.length;
            integer_vectors.push(value.slice());
            vectors.set(key, index);
          }
          return [2, index];
        }
        return [0, ...value.map(encode)];
      }
      if (value !== null && typeof value === "object") {
        const keys = Object.keys(value), key = JSON.stringify(keys);
        let index = shapes.get(key);
        if (index === undefined) {
          index = object_keys.length;
          object_keys.push(keys);
          shapes.set(key, index);
        }
        return [1, index, ...keys.map(name => encode(value[name]))];
      }
      ensure(value === null || ["string","number","boolean"].includes(typeof value), "Non-JSON value");
      return value;
    }
    const root = encode(graph);
    return {schema, source: sourceIdentity, source_serialization: "JSON.stringify(graph) + newline", integer_vectors, object_keys, root};
  }
  function access(packet) {
    ensure(packet && packet.schema === schema, "Unexpected packed schema");
    function decode(value) {
      if (!Array.isArray(value)) return value;
      if (value[0] === 0) return value.slice(1).map(decode);
      if (value[0] === 2) {
        ensure(value.length === 2 && Array.isArray(packet.integer_vectors[value[1]]), "Bad vector reference");
        return packet.integer_vectors[value[1]].slice();
      }
      ensure(value[0] === 1, "Bad container tag");
      const keys = packet.object_keys[value[1]];
      ensure(Array.isArray(keys) && value.length === keys.length + 2, "Bad object shape");
      return Object.fromEntries(keys.map((key, i) => [key, decode(value[i + 2])]));
    }
    function fieldEncoded(value, name) {
      ensure(Array.isArray(value) && value[0] === 1, "Expected encoded object");
      const keys = packet.object_keys[value[1]], index = keys.indexOf(name);
      ensure(index >= 0, "Missing field " + name);
      return value[index + 2];
    }
    function top(name) { return decode(fieldEncoded(packet.root, name)); }
    function* records(name) {
      const table = fieldEncoded(packet.root, name);
      ensure(Array.isArray(table) && table[0] === 0, "Expected record array");
      for (let index = 1; index < table.length; index++) yield decode(table[index]);
    }
    function* endpointOrigins() {
      const table = fieldEncoded(packet.root, "q1_queries");
      ensure(Array.isArray(table) && table[0] === 0, "Expected Q1 record array");
      for (let record = 1; record < table.length; record++) {
        const q = table[record];
        const query_index = decode(fieldEncoded(q, "index"));
        const Q3 = decode(fieldEncoded(q, "Q3"));
        const rows = fieldEncoded(q, "kept_endpoints");
        ensure(Array.isArray(rows) && rows[0] === 0, "Expected endpoint rows");
        for (let position = 1; position < rows.length; position++) {
          const row = decode(rows[position]);
          ensure(Array.isArray(row) && row.length === 3, "Bad endpoint triple");
          yield {origin: [query_index, position - 1], Q3: Q3.slice(), Q1: row[0], source_endpoint: row[1], image_endpoint: row[2]};
        }
      }
    }
    return {unpack: () => decode(packet.root), top, records, endpointOrigins};
  }
  return {pack, access};
}
