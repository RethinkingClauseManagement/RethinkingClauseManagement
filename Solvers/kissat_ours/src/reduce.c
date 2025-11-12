#include "reduce.h"
#include "allocate.h"
#include "collect.h"
#include "inline.h"
#include "print.h"
#include "rank.h"
#include "report.h"
#include "tiers.h"
#include "trail.h"

#include <inttypes.h>
#include <math.h>

bool kissat_reducing (kissat *solver) {
  if (!GET_OPTION (reduce))
    return false;
  if (!solver->statistics.clauses_redundant)
    return false;
  if (CONFLICTS < solver->limits.reduce.conflicts)
    return false;
  return true;
}

bool kissat_decaying (kissat *solver) {
  
 
  if ((CONFLICTS & ((1<<12)-1)))  
    return false;
  return true;
}

void kissat_decay (kissat *solver) {
  for (all_clauses (c)) {
    if (!c->redundant)
      continue;
    if (c->garbage)
      continue;
    if (c->lru_time_stamp)
      --c->lru_time_stamp;
  }
}

// void kissat_decay (kissat *solver) {
//   uint64_t lru_sum[26] = {0};
//   uint64_t lru_count[26] = {0};
//   for (all_clauses (c)) {
//     if (!c->redundant) continue;
//     if (c->garbage) continue;
//     if (c->glue >= 1 && c->glue <= 25) {
//       lru_sum[c->glue] += c->lru_time_stamp;
//       lru_count[c->glue]++;
//     }
//     if (c->lru_time_stamp)
//       --c->lru_time_stamp;
//   }
//   for (int i = 1; i <= 25; ++i) {
//     if (lru_count[i])
//       solver->average_score[i] = (unsigned)round((double)lru_sum[i] / lru_count[i]);
//     else
//       solver->average_score[i] = 0;
//   }
// }

bool kissat_observing (kissat *solver) {
  if (CONFLICTS==150000)
    return true;
  return false;
}



void kissat_observe(kissat *solver) {
    FILE *fp = fopen("./score_matrix.txt", "w");
    if (!fp) return;

    fprintf(fp, "     ");
    for (int j = 1; j <= 30; ++j) {
        fprintf(fp, "%5d ", j);
    }
    fprintf(fp, "\n");

    for (int i = 1; i <= 30; ++i) {
        fprintf(fp, "%3d: ", i);
        for (int j = 1; j <= 30; ++j) {
            uint64_t avg = 0;
            if (solver->clause_count[i][j] != 0) {
                avg = (uint64_t)((double)solver->total_score[i][j] / (double)solver->clause_count[i][j]);
            }
            fprintf(fp, "%5" PRIu64 " ", avg);
        }
        fprintf(fp, "\n");
    }

    fclose(fp);
}

typedef struct reducible reducible;

struct reducible {
  uint64_t rank;
  unsigned ref;
};

#define RANK_REDUCIBLE(RED) (RED).rank

// clang-format off
typedef STACK (reducible) reducibles;
// clang-format on

static bool collect_reducibles (kissat *solver, reducibles *reds,
                                reference start_ref) {
  assert (start_ref != INVALID_REF);
  assert (start_ref <= SIZE_STACK (solver->arena));
  ward *const arena = BEGIN_STACK (solver->arena);
  clause *start = (clause *) (arena + start_ref);
  const clause *const end = (clause *) END_STACK (solver->arena);
  assert (start < end);
  while (start != end && !start->redundant)
    start = kissat_next_clause (start);
  if (start == end) {
    solver->first_reducible = INVALID_REF;
    LOG ("no reducible clause candidate left");
    return false;
  }
  const reference redundant = (ward *) start - arena;
#ifdef LOGGING
  if (redundant < solver->first_reducible)
    LOG ("updating start of redundant clauses from %zu to %zu",
         (size_t) solver->first_reducible, (size_t) redundant);
  else
    LOG ("no update to start of redundant clauses %zu",
         (size_t) solver->first_reducible);
#endif
  solver->first_reducible = redundant;
  const unsigned tier1 = TIER1;
  const unsigned tier2 = MAX (tier1, TIER2);
  assert (tier1 <= tier2);
  for (clause *c = start; c != end; c = kissat_next_clause (c)) {
    if (!c->redundant)
      continue;
    if (c->garbage)
      continue;
    const unsigned used = c->used;
    if (used)
      c->used = used - 1;
    if (c->reason)
      continue;

    //  const unsigned glue = c->glue;
    // if (glue <= tier1 && used)
    //   continue;
    // if (glue <= tier2 && used >= MAX_USED - 1)
    //   continue;
    if(c->lru_time_stamp){
        continue;
    }
#if 1
   
    assert (kissat_clause_in_arena (solver, c));
    reducible red;
#if 1
    // const uint64_t negative_size = ~c->size;
    // const uint64_t negative_glue = ~c->glue;
    // red.rank = negative_size | (negative_glue << 32);
   /* const uint64_t negative_size = ~c->size;
    const uint64_t negative_glue = ~c->glue;
    uint64_t all_used_num = c->all_used_num;
    if(all_used_num>UINT32_MAX)all_used_num=UINT32_MAX;
    red.rank = negative_size | (negative_glue << 16) | (all_used_num << 32);*/
    const uint64_t negative_size = ~c->size;
    red.rank = negative_size;
#else
    if(c->size<1000&&c->glue<1000){
      if(solver->clause_count[c->glue][c->size]){
        red.rank = (uint64_t)((double)solver->total_score[c->glue][c->size]/(double)solver->clause_count[c->glue][c->size]);
        // red.rank = ~red.rank;
      }
      else
        red.rank = 0;
    }
    else 
      red.rank = 0;
#endif
    red.ref = (ward *) c - arena;
    PUSH_STACK (*reds, red);
#else
    
    const uint64_t lru_time_stamp = c->lru_time_stamp;
    assert (kissat_clause_in_arena (solver, c));
    reducible red;
    // red.rank = lru_time_stamp;
    red.rank = ~lru_time_stamp; 
    red.ref = (ward *) c - arena;
    PUSH_STACK (*reds, red);
#endif
  }
  if (EMPTY_STACK (*reds)) {
    kissat_phase (solver, "reduce", GET (reductions),
                  "did not find any reducible redundant clause");
    return false;
  }
  return true;
}

#define USEFULNESS RANK_REDUCIBLE

static void sort_reducibles (kissat *solver, reducibles *reds) {
  RADIX_STACK (reducible, uint64_t, *reds, USEFULNESS);
}

static void mark_less_useful_clauses_as_garbage (kissat *solver,
                                                 reducibles *reds) {
  statistics *statistics = &solver->statistics;
  const double high = GET_OPTION (reducehigh) * 0.1;
  const double low = GET_OPTION (reducelow) * 0.1;
  double percent;
  if (low < high) {
    const double delta = high - low;
    percent = high - delta / log10 (statistics->reductions + 9);
  } else
    percent = low;
  const double fraction = percent / 100.0;
  const size_t size = SIZE_STACK (*reds);
  size_t target = size * fraction;
#ifndef QUIET
  const size_t clauses =
      statistics->clauses_irredundant + statistics->clauses_redundant;
  kissat_phase (solver, "reduce", GET (reductions),
                "reducing %zu (%.0f%%) out of %zu (%.0f%%) "
                "reducible clauses",
                target, kissat_percent (target, size), size,
                kissat_percent (size, clauses));
#endif
  unsigned reduced = 0, reduced1 = 0, reduced2 = 0, reduced3 = 0;
  ward *arena = BEGIN_STACK (solver->arena);
  const reducible *const begin = BEGIN_STACK (*reds);
  const reducible *const end = END_STACK (*reds);
  const unsigned tier1 = TIER1;
  const unsigned tier2 = TIER2;
  for (const reducible *p = begin; p != end && target--; p++) {
    clause *c = (clause *) (arena + p->ref);
    assert (kissat_clause_in_arena (solver, c));
    assert (!c->garbage);
    assert (!c->reason);
    assert (c->redundant);
    LOGCLS (c, "reducing");
    kissat_mark_clause_as_garbage (solver, c);
    reduced++;
    if (c->glue <= tier1)
      reduced1++;
    else if (c->glue <= tier2)
      reduced2++;
    else
      reduced3++;
  }
  ADD (clauses_reduced_tier1, reduced1);
  ADD (clauses_reduced_tier2, reduced2);
  ADD (clauses_reduced_tier3, reduced3);
  ADD (clauses_reduced, reduced);
}

int kissat_reduce (kissat *solver) {
  START (reduce);
  INC (reductions);
  kissat_phase (solver, "reduce", GET (reductions),
                "reduce limit %" PRIu64 " hit after %" PRIu64 " conflicts",
                solver->limits.reduce.conflicts, CONFLICTS);
  kissat_compute_and_set_tier_limits (solver);
  bool compact = kissat_compacting (solver);
  reference start = compact ? 0 : solver->first_reducible;
  if (start != INVALID_REF) {
#ifndef QUIET
    size_t arena_size = SIZE_STACK (solver->arena);
    size_t words_to_sweep = arena_size - start;
    size_t bytes_to_sweep = sizeof (word) * words_to_sweep;
    kissat_phase (solver, "reduce", GET (reductions),
                  "reducing clauses after offset %" REFERENCE_FORMAT
                  " in arena",
                  start);
    kissat_phase (solver, "reduce", GET (reductions),
                  "reducing %zu words %s %.0f%%", words_to_sweep,
                  FORMAT_BYTES (bytes_to_sweep),
                  kissat_percent (words_to_sweep, arena_size));
#endif
    if (kissat_flush_and_mark_reason_clauses (solver, start)) {
      reducibles reds;
      INIT_STACK (reds);
      if (collect_reducibles (solver, &reds, start)) {
        sort_reducibles (solver, &reds);
        mark_less_useful_clauses_as_garbage (solver, &reds);
        RELEASE_STACK (reds);
        kissat_sparse_collect (solver, compact, start);
      } else if (compact)
        kissat_sparse_collect (solver, compact, start);
      else
        kissat_unmark_reason_clauses (solver, start);
    } else
      assert (solver->inconsistent);
  } else
    kissat_phase (solver, "reduce", GET (reductions), "nothing to reduce");
  kissat_classify (solver);
  UPDATE_CONFLICT_LIMIT (reduce, reductions, SQRT, false);
  solver->last.conflicts.reduce = CONFLICTS;
  REPORT (0, '-');
  STOP (reduce);
  return solver->inconsistent ? 20 : 0;
}
