import { init } from "z3-solver/build/node.js";

type Api = Awaited<ReturnType<typeof init>>;
let api: Api | undefined;

export const loadZ3 = async (): Promise<Api> => {
  if (!api) {
    api = await init();
    // Characters are UTF-16 code units here. By default Z3 also has larger ones, which no JavaScript string can hold as one unit.
    api.Z3.global_param_set("encoding", "bmp");
  }
  return api;
};

/** What is used here of the module that runs Z3. The package declares it as `any`. */
interface Emscripten {
  _malloc(bytes: number): number;
  _free(at: number): void;
  HEAPU32: Uint32Array;
  _async_Z3_eval_smtlib2_string: unknown;
  async_call(run: unknown, ctx: unknown, text: number): Promise<string>;
}

/**
 * Run SMT-LIB text in a Z3 context.
 *
 * Do not use `Z3.eval_smtlib2_string` for this. It passes the text in stack memory that is released
 * before the worker thread reads it, so another call can change a goal on its way to the solver.
 * Here the text lives on the heap until the answer is back.
 */
export const evaluate = async (ctx: unknown, text: string): Promise<string> => {
  const { em } = (await loadZ3()) as { em: Emscripten };
  const bytes = new TextEncoder().encode(text);
  // Whole words, with at least one zero byte left at the end as the terminator.
  const words = new Uint32Array(Math.floor(bytes.length / 4) + 1);
  new Uint8Array(words.buffer).set(bytes);
  const at: number = em._malloc(words.byteLength);
  if (!at) throw new Error("Z3 is out of memory");
  try {
    em.HEAPU32.set(words, at >>> 2);
    return await em.async_call(em._async_Z3_eval_smtlib2_string, ctx, at);
  } finally {
    em._free(at);
  }
};
