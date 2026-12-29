function createClosingOriginalEndpointAdapter(arithmetic, arithmeticBlob) {
  "use strict";
  const ARITHMETIC_BLOB = "e7447eb740c85e57f42b4b9b7ee9a41f7b8d81d7";
  const RAW_LEAN = "c8348d3844540d1ec63d21220e05aa2ae550e5a2";
  const ACTUAL_LEAN = "a67a9536be81adfa05454766a33324efdb5959e2";
  const CHECKER_BLOB = "b272a41cf15e1ef4c6490f697f9558af5a630087";
  if (arithmeticBlob !== ARITHMETIC_BLOB || arithmetic === null ||
      typeof arithmetic !== "object" ||
      typeof arithmetic.exitCarry !== "function" ||
      typeof arithmetic.aligned !== "function") {
    throw new TypeError("The exact pinned arithmetic-export factory is required");
  }

  function fail(message) { throw new TypeError(message); }
  function own(object, key) {
    const descriptor = Object.getOwnPropertyDescriptor(object, key);
    if (!descriptor || !Object.prototype.hasOwnProperty.call(descriptor, "value")) {
      fail("Missing or accessor input field: " + key);
    }
    return descriptor.value;
  }
  function array(value, label) {
    if (!Array.isArray(value)) fail(label + " must be an array");
    const keys = Reflect.ownKeys(value);
    if (keys.length !== value.length + 1) fail(label + " must be a dense data array");
    for (let i = 0; i < value.length; i++) own(value, String(i));
    return value;
  }
  function keys(value, expected, label) {
    if (value === null || typeof value !== "object" || Array.isArray(value) ||
        (Object.getPrototypeOf(value) !== Object.prototype &&
         Object.getPrototypeOf(value) !== null)) fail(label + " must be a plain object");
    const actual = Reflect.ownKeys(value);
    if (actual.length !== expected.length ||
        actual.some(key => typeof key !== "string" || !expected.includes(key))) {
      fail(label + " has unknown or missing fields");
    }
    for (const key of expected) own(value, key);
  }
  function natural(value, label) {
    if (!Number.isSafeInteger(value) || value < 0) fail(label + " must be a safe natural");
  }
  function bit(value, label) {
    if (value !== 0 && value !== 1) fail(label + " must be a bit");
  }
  function git(value, label) {
    if (typeof value !== "string" || !/^[0-9a-f]{40}$/.test(value)) {
      fail(label + " must be an exact Git blob identity");
    }
  }
  function word(value, label) {
    array(value, label);
    if (value.length !== 10) fail(label + " must have exactly ten cells");
    for (const x of value) {
      if (!Number.isSafeInteger(x) || x < 0 || x > 18) {
        fail(label + " requires coefficients in 0..18");
      }
    }
  }
  function row(value, label) {
    array(value, label);
    if (value.length !== 3) fail(label + " must be [word, sourcePort, imagePort]");
    word(value[0], label + ".word");
    bit(value[1], label + ".sourcePort");
    bit(value[2], label + ".imagePort");
  }
  function pair(value, label) {
    array(value, label);
    if (value.length !== 2) fail(label + " must contain two endpoints");
    bit(value[0], label + ".sourcePort");
    bit(value[1], label + ".imagePort");
  }
  function sameWord(a, b) {
    return a.length === b.length && a.every((x, i) => x === b[i]);
  }
  function copyJson(value, ancestors) {
    if (value === null || typeof value === "string" || typeof value === "boolean") return value;
    if (typeof value === "number") {
      if (!Number.isFinite(value)) fail("Provenance contains a nonfinite number");
      return value;
    }
    if (typeof value !== "object") fail("Input must contain only JSON data");
    if (ancestors.has(value)) fail("Cyclic provenance is not supported");
    ancestors.add(value);
    let result;
    if (Array.isArray(value)) {
      array(value, "JSON array");
      result = value.map(item => copyJson(item, ancestors));
    } else {
      if (Object.getPrototypeOf(value) !== Object.prototype &&
          Object.getPrototypeOf(value) !== null) fail("Non-JSON provenance object");
      result = Object.create(null);
      for (const key of Reflect.ownKeys(value)) {
        if (typeof key !== "string") fail("Symbol provenance key");
        result[key] = copyJson(own(value, key), ancestors);
      }
    }
    ancestors.delete(value);
    return result;
  }

  // Literal recursion: [] keeps p; a::A recurs on A with (a+exitCarry A.reverse s)%10.
  function prefixSeamPad(image, sourceHighEndpoint, initialPad) {
    let pad = initialPad;
    for (let index = 0; index < image.length; index++) {
      const tailCarry = arithmetic.exitCarry(image.slice(index + 1).reverse(), sourceHighEndpoint);
      bit(tailCarry, "arithmetic tail carry");
      pad = (image[index] + tailCarry) % 10;
    }
    return pad;
  }

  // This inspects only the newly proposed arithmetic predicate, never the terminal checker.
  function inspectClosingRow(closingRow) {
    row(closingRow, "closing row");
    const image = arithmetic.aligned(closingRow[0].slice(), 0, closingRow[1]);
    word(image, "closing row image");
    const inlet = arithmetic.exitCarry(image.slice(), 1);
    const imagePort = closingRow[2];
    const totalReverse = arithmetic.exitCarry(image.slice().reverse(), imagePort);
    bit(inlet, "closing inlet");
    bit(totalReverse, "closing total reverse carry");
    const pad = prefixSeamPad(image, imagePort, 3 + totalReverse);
    const sum = pad + inlet;
    return { image, inlet, imagePort, initialPad: 3 + totalReverse, pad, sum,
      requiresOriginalZero: sum < imagePort,
      requiresOriginalOne: imagePort + 10 <= sum };
  }
  function possibleFromInspection(originalSourcePort, inspection) {
    return (!inspection.requiresOriginalZero || originalSourcePort === 0) &&
      (!inspection.requiresOriginalOne || originalSourcePort === 1);
  }
  function rowPossible(originalRow, closingRow) {
    row(originalRow, "original Q1 row");
    return possibleFromInspection(originalRow[1], inspectClosingRow(closingRow));
  }

  function validatePacket(packet) {
    keys(packet, ["schema", "input", "resolved_origins", "cover"], "packet");
    if (packet.schema !== "p196-original-q1-closing-endpoint-input/v1") fail("Unknown packet schema");
    const input = packet.input;
    keys(input, ["input_index", "Y", "endpoint_pairs", "origins", "provenance"], "input");
    natural(input.input_index, "input index");
    word(input.Y, "Q1 target");
    array(input.endpoint_pairs, "original endpoint pairs");
    if (input.endpoint_pairs.length === 0) fail("Original endpoint support is missing");
    const declaredPairs = new Set();
    for (const value of input.endpoint_pairs) {
      pair(value, "original endpoint pair");
      const key = value[0] + ":" + value[1];
      if (declaredPairs.has(key)) fail("Duplicate pair-set entry");
      declaredPairs.add(key);
    }
    array(input.origins, "original origin records");
    if (input.origins.length === 0) fail("Original origins are missing");
    const expectedRefs = [];
    for (let group = 0; group < input.origins.length; group++) {
      const origin = input.origins[group];
      keys(origin, ["q1_query", "endpoint_indices"], "original origin");
      natural(origin.q1_query, "Q1 query index");
      array(origin.endpoint_indices, "original endpoint indices");
      if (origin.endpoint_indices.length === 0) fail("Empty original origin record");
      for (let position = 0; position < origin.endpoint_indices.length; position++) {
        const endpointIndex = origin.endpoint_indices[position];
        natural(endpointIndex, "Q1 endpoint index");
        expectedRefs.push({ q1_query: origin.q1_query, endpoint_index: endpointIndex,
          origin_group: group, original_position: position });
      }
    }
    array(packet.resolved_origins, "resolved original origins");
    if (packet.resolved_origins.length !== expectedRefs.length) fail("Incomplete original resolution");
    const supportedPairs = new Set();
    for (let i = 0; i < expectedRefs.length; i++) {
      const resolved = packet.resolved_origins[i], expected = expectedRefs[i];
      keys(resolved, ["q1_query", "endpoint_index", "row", "provenance"], "resolved origin");
      natural(resolved.q1_query, "resolved Q1 query index");
      natural(resolved.endpoint_index, "resolved endpoint index");
      row(resolved.row, "resolved original Q1 row");
      if (resolved.q1_query !== expected.q1_query ||
          resolved.endpoint_index !== expected.endpoint_index ||
          !sameWord(resolved.row[0], input.Y)) fail("Original origin/word association mismatch");
      const key = resolved.row[1] + ":" + resolved.row[2];
      if (!declaredPairs.has(key)) fail("Undeclared original endpoint pair");
      supportedPairs.add(key);
    }
    if (supportedPairs.size !== declaredPairs.size) fail("Unsupported original endpoint pair");

    const cover = packet.cover;
    keys(cover, ["schema", "input_index", "target", "scope", "complete", "artifact",
      "query_index", "roots", "checker", "entries", "provenance"], "closing cover");
    if (cover.schema !== "p196-saved-ten-cell-terminal-cover/v1") fail("Unknown cover schema");
    natural(cover.input_index, "cover input index");
    natural(cover.query_index, "cover query index");
    word(cover.target, "cover target");
    if (cover.input_index !== input.input_index || !sameWord(cover.target, input.Y)) {
      fail("Closing cover belongs to a different input");
    }
    if (cover.complete !== true) fail("Unknown or incomplete closing coverage");
    if (cover.scope !== "ClosingTerminalRows" &&
        cover.scope !== "ClosingTerminalRows_with_ClosingLongRowPossible") {
      fail("Unknown closing coverage scope");
    }
    git(cover.artifact, "saved cover artifact");
    keys(cover.checker, ["git_blob", "state", "endpoint"], "saved terminal filter");
    if (cover.checker.git_blob !== CHECKER_BLOB || cover.checker.state !== 1 ||
        cover.checker.endpoint !== "row.sourcePort") fail("Wrong saved terminal filter");
    array(cover.roots, "closing inverse roots");
    if (cover.roots.length !== 2) fail("Both closing inverse roots are required");
    const parameters = [[0, 1, 0, 0, 3], [0, 1, 0, 1, 4]];
    for (let ordinal = 0; ordinal < 2; ordinal++) {
      const root = cover.roots[ordinal];
      keys(root, ["root_id", "seed", "parameters", "complete"], "closing root");
      natural(root.root_id, "saved root id");
      array(root.seed, "saved root seed");
      array(root.parameters, "saved root parameters");
      if (root.seed.length !== 0 || !sameWord(root.parameters, parameters[ordinal]) ||
          root.complete !== true) fail("Wrong or incomplete saved closing root");
    }
    array(cover.entries, "saved terminal cover entries");
    for (const entry of cover.entries) {
      keys(entry, ["row", "origin_refs", "provenance"], "saved cover entry");
      row(entry.row, "saved closing endpoint row");
      array(entry.origin_refs, "saved closing row origins");
      if (entry.origin_refs.length === 0) fail("Closing row origin is missing");
      for (const ref of entry.origin_refs) {
        keys(ref, ["git_blob", "query_index", "row_index", "provenance"], "closing row origin");
        git(ref.git_blob, "closing origin artifact");
        natural(ref.query_index, "closing origin query index");
        natural(ref.row_index, "closing origin row index");
        if (ref.query_index !== cover.query_index) fail("Closing row belongs to a different query");
      }
    }
    return expectedRefs;
  }

  function refineSavedInput(inputPacket) {
    // Clone/validate all records before inspecting any row. Errors never become a rejection.
    const packet = copyJson(inputPacket, new Set());
    const references = validatePacket(packet);
    const inspections = packet.cover.entries.map(entry => inspectClosingRow(entry.row));
    const pairDecisions = packet.input.endpoint_pairs.map(originalPair => {
      const compatibleCoverIndices = [], incompatibleCoverIndices = [], originPositions = [];
      for (let i = 0; i < inspections.length; i++) {
        (possibleFromInspection(originalPair[0], inspections[i]) ?
          compatibleCoverIndices : incompatibleCoverIndices).push(i);
      }
      for (let i = 0; i < packet.resolved_origins.length; i++) {
        const original = packet.resolved_origins[i].row;
        if (original[1] === originalPair[0] && original[2] === originalPair[1]) originPositions.push(i);
      }
      return { originalPair: originalPair.slice(), originalOriginPositions: originPositions,
        compatibleCoverIndices, incompatibleCoverIndices,
        status: compatibleCoverIndices.length === 0 ?
          "rejected_under_supplied_complete_cover" : "retained" };
    });
    const originDecisions = packet.resolved_origins.map((origin, position) => {
      const decisionIndex = pairDecisions.findIndex(decision =>
        decision.originalPair[0] === origin.row[1] && decision.originalPair[1] === origin.row[2]);
      if (decisionIndex < 0) fail("Unresolved original decision");
      return { position, reference: references[position], pairDecisionIndex: decisionIndex,
        status: pairDecisions[decisionIndex].status };
    });
    return {
      schema: "p196-original-q1-closing-endpoint-result/v1",
      sourceBinding: { arithmetic: ARITHMETIC_BLOB, rawLean: RAW_LEAN, actualLean: ACTUAL_LEAN },
      originalInput: packet.input, resolvedOriginalOrigins: packet.resolved_origins,
      closingCover: packet.cover, closingRowInspections: inspections,
      pairDecisions, originDecisions,
      status: pairDecisions.every(decision =>
        decision.status === "rejected_under_supplied_complete_cover") ?
        "rejected_under_supplied_complete_cover" : "retained",
      syntheticShort: {
        representation: "included in the same complete ten-cell terminal cover",
        syntheticRowIsNotActualM: true,
        endpointPair: [1, 0], forcedPadPlusInlet: 2,
        necessaryPredicateAlwaysTrueUnderSyntheticMap: true
      },
      qualification: "Conditional saved-cover refinement only. Completeness and supplied artifact/origin references require external custody verification. No Q0 identity, physical realization, terminal recheck, inverse evaluation or original-pair equality is inferred."
    };
  }

  return Object.freeze({ inspectClosingRow, rowPossible, refineSavedInput });
}
