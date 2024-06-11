#@ use mach.asm.X86

    .text
    .globl  isqrt

isqrt:
        xorq    %rax, %rax      # c dans %rax (car return c à la fin)
        movq    $1,  %rcx       # s dans %rcx (caller-save)
#@ assert rax[u] = 0
#@ assert rax    = 0
        jmp     T1
L1:     incq    %rax
        leaq    1(%rcx, %rax, 2), %rcx
T1:
#@ assert    0 <= rax[u]*rax[u] <= rdi[u]
#@ invariant rcx[u] = (rax[u]+1) * (rax[u]+1)
        cmpq    %rdi, %rcx      # s <= n ?
        jle     L1
#@ assert rax[u] * rax[u] <= rdi[u] < (rax[u]+1)*(rax[u]+1)
        ret


##   int n;
##   for (n = 0; n <= 20; n++)
##     printf("sqrt(%2d) = %2d\n", n, isqrt(n));
##   return 0;
## }

## main:
##         pushq   %rbx            # sauvegarde %rbx et aligne la pile
##         movq    $0, %rbx                # n dans %rbx (callee-save)
## 1:      movq    %rbx, %rdi
##         call    isqrt
##         movq $format, %rdi   # premier argument (format)
##         movq    %rbx, %rsi      # deuxième argument (n)
##         movq    %rax, %rdx      # troisième argument (isqrt(n))
##         xorq    %rax, %rax      # %rax = 0 = pas de registres vecteurs
##  call    printf
##         incq    %rbx            # n++
##         cmpq    $20, %rbx       # n <= 20 ?
##         jle     1b
##         xorq    %rax, %rax      # sortie avec code 0
##         popq    %rbx
##  ret
##

##         .data
## format:
##         .string "sqrt(%2d) = %2d\n"

